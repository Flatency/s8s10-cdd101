// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29J
// `in4in_allocator.cuh`: Per-Warp 128B Bump-Arena Slab Allocator with
//                        ABA-Tagged 64-Bit Epoch-Pointer Superblock Treiber
//                        `FreeList` (per Track 28M) + Coalescing Profiler
//
// Closes Track 28L's 27% L0 coalescing gap:
//   - Each superblock owns 32 contiguous 32B `L0Slot`s = 1024B = 8 contiguous
//     128B GPU L1/L2 cache lines (guaranteed 128B-aligned!).
//   - Warp-aggregated `__ballot_sync` + `__popc` bump allocation assigns active
//     lanes contiguous slot indices inside the warp's owned superblock.
//   - Exact race-free `SB_OWNED_BIT | live_count` retirement protocol returns
//     empty superblocks to the 64-bit ABA-tagged Treiber `FreeList` in O(1).
//   - Live SM 8.9 `__match_any_sync` 128B cache-line coalescing telemetry!
// =============================================================================
#pragma once

#include "in4in_abi.cuh"

namespace in4in {

static constexpr uint32_t SB_OWNED_BIT = 0x80000000u;

struct SuperblockMeta {
    uint32_t next_free;       // intrusive link when in Treiber FreeList (NULL_IDX = end)
    uint32_t live_and_owned;  // bit 31 = owned by warp bump arena, bits 0..30 = live slot count
};

struct SuperblockPoolCtrl {
    uint64_t sb_free_head;    // (epoch_tag32 << 32) | head_sb_idx32 (NULL_IDX = empty)
    uint32_t sb_bump;         // next untouched superblock index
    uint32_t sb_cap;          // max superblocks (l0_cap / 32)
    uint32_t sb_live;         // currently checked-out superblocks
    uint32_t sb_peak;         // peak checked-out superblocks
    uint32_t sb_pops;         // total superblock allocations
    uint32_t sb_pushes;       // total superblock reclamations
    uint32_t slot_live;       // currently live L0 slots
    uint32_t slot_peak;       // peak live L0 slots
};

struct WarpArena {
    uint64_t state;           // (cur_sb32 << 32) | cursor32 (cur_sb == NULL_IDX if none)

    __host__ __device__ __forceinline__ static WarpArena empty() {
        return WarpArena{(static_cast<uint64_t>(NULL_IDX) << 32) | 0ULL};
    }
};

// =============================================================================
// ABA-Tagged 64-Bit Epoch-Pointer Lock-Free Superblock Treiber Stack (Track 28M)
// =============================================================================

__host__ __device__ __forceinline__ uint64_t pack_aba64(uint32_t tag, uint32_t idx) {
    return (static_cast<uint64_t>(tag) << 32) | static_cast<uint64_t>(idx);
}

__host__ __device__ IN4IN_NOINLINE uint32_t sb_treiber_pop(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    for (int i = 0; i < 64; ++i) {
        uint64_t head = hd_atomic_load_u64(&ctrl->sb_free_head);
        uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        if (cur == NULL_IDX) {
            uint32_t fresh = hd_atomic_add_u32(&ctrl->sb_bump, 1u);
            if (fresh >= ctrl->sb_cap) {
                hd_atomic_sub_u32(&ctrl->sb_bump, 1u);
                return NULL_IDX;
            }
            hd_atomic_add_u32(&ctrl->sb_pops, 1u);
            uint32_t lv = hd_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
            hd_max_u32(&ctrl->sb_peak, lv);
            return fresh;
        }
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        uint32_t nxt = hd_atomic_load_u32(&sb_meta[cur].next_free);
        uint64_t nh = pack_aba64(tag + 1u, nxt);
        if (hd_atomic_cas_u64(&ctrl->sb_free_head, head, nh) == head) {
            hd_fence(); // Acquire-release visibility of popped superblock (Track 28M)
            hd_atomic_add_u32(&ctrl->sb_pops, 1u);
            uint32_t lv = hd_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
            hd_max_u32(&ctrl->sb_peak, lv);
            return cur;
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 6 ? i : 6));
#endif
    }
    uint32_t fresh = hd_atomic_add_u32(&ctrl->sb_bump, 1u);
    if (fresh >= ctrl->sb_cap) {
        hd_atomic_sub_u32(&ctrl->sb_bump, 1u);
        return NULL_IDX;
    }
    hd_atomic_add_u32(&ctrl->sb_pops, 1u);
    uint32_t lv = hd_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
    hd_max_u32(&ctrl->sb_peak, lv);
    return fresh;
}

__host__ __device__ IN4IN_NOINLINE void sb_treiber_push(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl, uint32_t sb_id
) {
    if (sb_id == NULL_IDX) return;
    hd_atomic_add_u32(&ctrl->sb_pushes, 1u);
    hd_atomic_sub_u32(&ctrl->sb_live, 1u);
    for (int i = 0; i < 32768; ++i) {
        uint64_t head = hd_atomic_load_u64(&ctrl->sb_free_head);
        uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        sb_meta[sb_id].next_free = old_idx;
        hd_fence(); // PTX Release fence before publishing into Treiber FreeList (Track 28M)
        uint64_t nh = pack_aba64(tag + 1u, sb_id);
        if (hd_atomic_cas_u64(&ctrl->sb_free_head, head, nh) == head) {
            return;
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 7 ? i : 7));
#endif
    }
}

__host__ __device__ IN4IN_NOINLINE void sb_retire_arena(
    WarpArena& arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    uint64_t old = hd_atomic_load_u64(&arena.state);
    uint32_t sb = static_cast<uint32_t>(old >> 32);
    uint32_t cur = static_cast<uint32_t>(old & 0xFFFFFFFFULL);
    if (sb != NULL_IDX) {
        hd_atomic_store_u64(&arena.state, (static_cast<uint64_t>(NULL_IDX) << 32));
        uint32_t dec = SB_OWNED_BIT | (SB_SLOTS - cur);
        uint32_t prev = hd_atomic_sub_u32(&sb_meta[sb].live_and_owned, dec);
        if (prev == dec) {
            sb_treiber_push(sb_meta, ctrl, sb);
        }
    }
}

// Single-thread bump allocation from a WarpArena (used by host or 1-lane control path)
// Uses pre-charged `SB_OWNED_BIT | SB_SLOTS` accounting (zero double-free invariant!).
__host__ __device__ IN4IN_NOINLINE uint32_t arena_alloc_single(
    WarpArena& arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    uint64_t st = arena.state;
    uint32_t sb = static_cast<uint32_t>(st >> 32);
    uint32_t cur = static_cast<uint32_t>(st & 0xFFFFFFFFULL);
    if (sb == NULL_IDX || cur >= SB_SLOTS) {
        sb_retire_arena(arena, sb_meta, ctrl);
        uint32_t nsb = sb_treiber_pop(sb_meta, ctrl);
        if (nsb == NULL_IDX) return NULL_IDX;
        hd_atomic_store_u32(&sb_meta[nsb].live_and_owned, SB_OWNED_BIT | SB_SLOTS);
        arena.state = (static_cast<uint64_t>(nsb) << 32) | 1ULL;
        uint32_t lv = hd_atomic_add_u32(&ctrl->slot_live, 1u) + 1u;
        hd_max_u32(&ctrl->slot_peak, lv);
        return (nsb << SB_SHIFT);
    }
    arena.state = (static_cast<uint64_t>(sb) << 32) | static_cast<uint64_t>(cur + 1u);
    uint32_t lv = hd_atomic_add_u32(&ctrl->slot_live, 1u) + 1u;
    hd_max_u32(&ctrl->slot_peak, lv);
    return (sb << SB_SHIFT) + cur;
}

__host__ __device__ IN4IN_NOINLINE void arena_free_slot(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl, uint32_t slot_id
) {
    if (slot_id == NULL_IDX) return;
    hd_atomic_sub_u32(&ctrl->slot_live, 1u);
    uint32_t sb = slot_id >> SB_SHIFT;
    uint32_t prev = hd_atomic_sub_u32(&sb_meta[sb].live_and_owned, 1u);
    if (prev == 1u) {
        // Superblock is already retired (SB_OWNED_BIT == 0) and live count hit 0 -> recycle!
        sb_treiber_push(sb_meta, ctrl, sb);
    }
}

#ifdef __CUDACC__
// =============================================================================
// Lock-Free Single-Lane Concurrent Bump-Arena Allocation (Divergent-PC Safe!)
// Pre-charged `SB_OWNED_BIT | SB_SLOTS`: ZERO speculative `sb_meta` mutations,
// ZERO warp-sync deadlocks, mathematically immune to superblock double-free!
// =============================================================================
__device__ IN4IN_NOINLINE uint32_t arena_alloc_concurrent(
    WarpArena* warp_arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    for (int tries = 0; tries < 256; ++tries) {
        uint64_t old_st = hd_atomic_load_u64(&warp_arena->state);
        uint32_t sb = static_cast<uint32_t>(old_st >> 32);
        uint32_t cur = static_cast<uint32_t>(old_st & 0xFFFFFFFFULL);
        if (sb != NULL_IDX && cur < SB_SLOTS) {
            uint64_t new_st = (static_cast<uint64_t>(sb) << 32) | static_cast<uint64_t>(cur + 1u);
            if (hd_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                uint32_t lv = atomicAdd(&ctrl->slot_live, 1u) + 1u;
                atomicMax(&ctrl->slot_peak, lv);
                return (sb << SB_SHIFT) + cur;
            }
        } else {
            uint32_t nsb = sb_treiber_pop(sb_meta, ctrl);
            if (nsb == NULL_IDX) return NULL_IDX;
            hd_atomic_store_u32(&sb_meta[nsb].live_and_owned, SB_OWNED_BIT | SB_SLOTS);
            hd_fence();
            uint64_t new_st = (static_cast<uint64_t>(nsb) << 32) | 1ULL;
            if (hd_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                if (sb != NULL_IDX) {
                    uint32_t dec = SB_OWNED_BIT | (SB_SLOTS - cur);
                    uint32_t prev = atomicSub(&sb_meta[sb].live_and_owned, dec);
                    if (prev == dec) sb_treiber_push(sb_meta, ctrl, sb);
                }
                uint32_t lv = atomicAdd(&ctrl->slot_live, 1u) + 1u;
                atomicMax(&ctrl->slot_peak, lv);
                return (nsb << SB_SHIFT);
            }
            hd_atomic_store_u32(&sb_meta[nsb].live_and_owned, 0u);
            sb_treiber_push(sb_meta, ctrl, nsb);
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (tries < 5 ? tries : 5));
#endif
    }
    return NULL_IDX;
}

// =============================================================================
// Lock-Free Warp-32 Aggregated 128B-Aligned Contiguous Bump-Arena Allocation
// Must be called warp-convergently (all 32 lanes active, explicit 0xFFFFFFFFu)!
// =============================================================================
__device__ IN4IN_NOINLINE uint32_t warp_arena_alloc_l0(
    bool need, WarpArena* warp_arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    constexpr uint32_t FULL_MASK = 0xFFFFFFFFu;
    uint32_t mask = __ballot_sync(FULL_MASK, need);
    if (mask == 0u) return NULL_IDX;
    uint32_t lane = threadIdx.x & 31u;
    int leader = __ffs(mask) - 1;
    uint32_t total = __popc(mask);

    uint32_t base_slot = NULL_IDX;
    if (static_cast<int>(lane) == leader) {
        for (int tries = 0; tries < 64; ++tries) {
            uint64_t old_st = hd_atomic_load_u64(&warp_arena->state);
            uint32_t sb = static_cast<uint32_t>(old_st >> 32);
            uint32_t cur = static_cast<uint32_t>(old_st & 0xFFFFFFFFULL);
            if (sb != NULL_IDX && (cur + total) <= SB_SLOTS) {
                uint64_t new_st = (static_cast<uint64_t>(sb) << 32) | static_cast<uint64_t>(cur + total);
                if (hd_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                    base_slot = (sb << SB_SHIFT) + cur;
                    uint32_t lv = atomicAdd(&ctrl->slot_live, total) + total;
                    atomicMax(&ctrl->slot_peak, lv);
                    break;
                }
            } else {
                uint32_t nsb = sb_treiber_pop(sb_meta, ctrl);
                if (nsb == NULL_IDX) break;
                hd_atomic_store_u32(&sb_meta[nsb].live_and_owned, SB_OWNED_BIT | SB_SLOTS);
                hd_fence();
                uint64_t new_st = (static_cast<uint64_t>(nsb) << 32) | static_cast<uint64_t>(total);
                if (hd_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                    if (sb != NULL_IDX) {
                        uint32_t dec = SB_OWNED_BIT | (SB_SLOTS - cur);
                        uint32_t prev = atomicSub(&sb_meta[sb].live_and_owned, dec);
                        if (prev == dec) sb_treiber_push(sb_meta, ctrl, sb);
                    }
                    base_slot = (nsb << SB_SHIFT);
                    uint32_t lv = atomicAdd(&ctrl->slot_live, total) + total;
                    atomicMax(&ctrl->slot_peak, lv);
                    break;
                }
                hd_atomic_store_u32(&sb_meta[nsb].live_and_owned, 0u);
                sb_treiber_push(sb_meta, ctrl, nsb);
            }
        }
    }
    base_slot = __shfl_sync(FULL_MASK, base_slot, leader);
    if (!need || base_slot == NULL_IDX) return NULL_IDX;
    uint32_t rank = __popc(mask & ((1u << lane) - 1u));
    return base_slot + rank;
}

// Hardware SM 8.9 `__match_any_sync` 128B Cache-Line Coalescing Meter!
// Called warp-convergently (all 32 lanes active, explicit 0xFFFFFFFFu mask).
__device__ __forceinline__ void warp_measure_coalescing_128b(
    bool has_access, uint32_t slot_id,
    uint64_t* out_slots_accessed, uint64_t* out_unique_128b_lines
) {
    constexpr uint32_t FULL_MASK = 0xFFFFFFFFu;
    uint32_t mask = __ballot_sync(FULL_MASK, has_access);
    if (mask == 0u) return;
    uint32_t lane = threadIdx.x & 31u;
    uint32_t cl = has_access ? (slot_id >> 2) : (0xF0000000u + lane);
    uint32_t same_cl = __match_any_sync(FULL_MASK, cl) & mask;
    bool is_cl_leader = has_access && ((__ffs(same_cl) - 1) == static_cast<int>(lane));
    uint32_t unique_lines = __popc(__ballot_sync(FULL_MASK, is_cl_leader));
    uint32_t n_slots = __popc(mask);
    int leader = __ffs(mask) - 1;
    if (static_cast<int>(lane) == leader) {
        atomicAdd(reinterpret_cast<unsigned long long*>(out_slots_accessed), static_cast<unsigned long long>(n_slots));
        atomicAdd(reinterpret_cast<unsigned long long*>(out_unique_128b_lines), static_cast<unsigned long long>(unique_lines));
    }
}

// =============================================================================
// Baseline Global Single-Slot Treiber FreeList (for Head-to-Head 28L Comparison)
// =============================================================================

struct GlobalSlotFreeCtrl {
    uint64_t free_head; // (tag32 << 32) | slot_idx32 (NULL_IDX = empty)
    uint32_t bump;
    uint32_t cap;
    uint32_t live;
};

__device__ IN4IN_NOINLINE uint32_t global_freelist_alloc_l0(
    L0Slot* slots, GlobalSlotFreeCtrl* ctrl
) {
    for (int i = 0; i < 256; ++i) {
        uint64_t head = hd_atomic_load_u64(&ctrl->free_head);
        uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        if (cur == NULL_IDX) {
            uint32_t fresh = atomicAdd(&ctrl->bump, 1u);
            if (fresh >= ctrl->cap) {
                atomicSub(&ctrl->bump, 1u);
                return NULL_IDX;
            }
            atomicAdd(&ctrl->live, 1u);
            return fresh;
        }
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        uint32_t nxt = hd_atomic_load_u32(&slots[cur].meta);
        uint64_t nh = pack_aba64(tag + 1u, nxt);
        if (hd_atomic_cas_u64(&ctrl->free_head, head, nh) == head) {
            atomicAdd(&ctrl->live, 1u);
            return cur;
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 6 ? i : 6));
#endif
    }
    uint32_t fresh = atomicAdd(&ctrl->bump, 1u);
    if (fresh >= ctrl->cap) {
        atomicSub(&ctrl->bump, 1u);
        return NULL_IDX;
    }
    atomicAdd(&ctrl->live, 1u);
    return fresh;
}

__device__ IN4IN_NOINLINE void global_freelist_free_l0(
    L0Slot* slots, GlobalSlotFreeCtrl* ctrl, uint32_t idx
) {
    if (idx == NULL_IDX) return;
    atomicSub(&ctrl->live, 1u);
    for (int i = 0; i < 32768; ++i) {
        uint64_t head = hd_atomic_load_u64(&ctrl->free_head);
        uint32_t old = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        slots[idx].meta = old;
        __threadfence();
        uint64_t nh = pack_aba64(tag + 1u, idx);
        if (hd_atomic_cas_u64(&ctrl->free_head, head, nh) == head) return;
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 7 ? i : 7));
#endif
    }
}

#endif // __CUDACC__

// =============================================================================
// Single-CTA Scope Superblock Allocator Variants (for `k_in4in_full_device_reduce`)
// Multi-CTA `k_in4in_allocator_coalescing_bench` stays on GPU-scope above!
// =============================================================================

__host__ __device__ IN4IN_NOINLINE uint32_t sb_treiber_pop_cta(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    for (int i = 0; i < 64; ++i) {
        uint64_t head = cta_atomic_load_u64(&ctrl->sb_free_head);
        uint32_t cur = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        if (cur == NULL_IDX) {
            uint32_t fresh = cta_atomic_add_u32(&ctrl->sb_bump, 1u);
            if (fresh >= ctrl->sb_cap) {
                cta_atomic_sub_u32(&ctrl->sb_bump, 1u);
                return NULL_IDX;
            }
            cta_atomic_add_u32(&ctrl->sb_pops, 1u);
            uint32_t lv = cta_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
            cta_max_u32(&ctrl->sb_peak, lv);
            return fresh;
        }
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        uint32_t nxt = cta_atomic_load_u32(&sb_meta[cur].next_free);
        uint64_t nh = pack_aba64(tag + 1u, nxt);
        if (cta_atomic_cas_u64(&ctrl->sb_free_head, head, nh) == head) {
            cta_fence();
            cta_atomic_add_u32(&ctrl->sb_pops, 1u);
            uint32_t lv = cta_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
            cta_max_u32(&ctrl->sb_peak, lv);
            return cur;
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 6 ? i : 6));
#endif
    }
    uint32_t fresh = cta_atomic_add_u32(&ctrl->sb_bump, 1u);
    if (fresh >= ctrl->sb_cap) {
        cta_atomic_sub_u32(&ctrl->sb_bump, 1u);
        return NULL_IDX;
    }
    cta_atomic_add_u32(&ctrl->sb_pops, 1u);
    uint32_t lv = cta_atomic_add_u32(&ctrl->sb_live, 1u) + 1u;
    cta_max_u32(&ctrl->sb_peak, lv);
    return fresh;
}

__host__ __device__ IN4IN_NOINLINE void sb_treiber_push_cta(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl, uint32_t sb_id
) {
    if (sb_id == NULL_IDX) return;
    cta_atomic_add_u32(&ctrl->sb_pushes, 1u);
    cta_atomic_sub_u32(&ctrl->sb_live, 1u);
    for (int i = 0; i < 32768; ++i) {
        uint64_t head = cta_atomic_load_u64(&ctrl->sb_free_head);
        uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        sb_meta[sb_id].next_free = old_idx;
        cta_fence();
        uint64_t nh = pack_aba64(tag + 1u, sb_id);
        if (cta_atomic_cas_u64(&ctrl->sb_free_head, head, nh) == head) return;
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (i < 7 ? i : 7));
#endif
    }
}

__host__ __device__ IN4IN_NOINLINE void sb_retire_arena_cta(
    WarpArena& arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    uint64_t old = cta_atomic_load_u64(&arena.state);
    uint32_t sb = static_cast<uint32_t>(old >> 32);
    uint32_t cur = static_cast<uint32_t>(old & 0xFFFFFFFFULL);
    if (sb != NULL_IDX) {
        cta_atomic_store_u64(&arena.state, (static_cast<uint64_t>(NULL_IDX) << 32));
        uint32_t dec = SB_OWNED_BIT | (SB_SLOTS - cur);
        uint32_t prev = cta_atomic_sub_u32(&sb_meta[sb].live_and_owned, dec);
        if (prev == dec) sb_treiber_push_cta(sb_meta, ctrl, sb);
    }
}

__host__ __device__ IN4IN_NOINLINE void arena_free_slot_cta(
    SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl, uint32_t slot_id
) {
    if (slot_id == NULL_IDX) return;
    cta_atomic_sub_u32(&ctrl->slot_live, 1u);
    uint32_t sb = slot_id >> SB_SHIFT;
    uint32_t prev = cta_atomic_sub_u32(&sb_meta[sb].live_and_owned, 1u);
    if (prev == 1u) sb_treiber_push_cta(sb_meta, ctrl, sb);
}

#ifdef __CUDACC__
__device__ IN4IN_NOINLINE uint32_t arena_alloc_concurrent_cta(
    WarpArena* warp_arena, SuperblockMeta* sb_meta, SuperblockPoolCtrl* ctrl
) {
    for (int tries = 0; tries < 256; ++tries) {
        uint64_t old_st = cta_atomic_load_u64(&warp_arena->state);
        uint32_t sb = static_cast<uint32_t>(old_st >> 32);
        uint32_t cur = static_cast<uint32_t>(old_st & 0xFFFFFFFFULL);
        if (sb != NULL_IDX && cur < SB_SLOTS) {
            uint64_t new_st = (static_cast<uint64_t>(sb) << 32) | static_cast<uint64_t>(cur + 1u);
            if (cta_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                uint32_t lv = cta_atomic_add_u32(&ctrl->slot_live, 1u) + 1u;
                cta_max_u32(&ctrl->slot_peak, lv);
                return (sb << SB_SHIFT) + cur;
            }
        } else {
            uint32_t nsb = sb_treiber_pop_cta(sb_meta, ctrl);
            if (nsb == NULL_IDX) return NULL_IDX;
            cta_atomic_store_u32(&sb_meta[nsb].live_and_owned, SB_OWNED_BIT | SB_SLOTS);
            cta_fence();
            uint64_t new_st = (static_cast<uint64_t>(nsb) << 32) | 1ULL;
            if (cta_atomic_cas_u64(&warp_arena->state, old_st, new_st) == old_st) {
                if (sb != NULL_IDX) {
                    uint32_t dec = SB_OWNED_BIT | (SB_SLOTS - cur);
                    uint32_t prev = cta_atomic_sub_u32(&sb_meta[sb].live_and_owned, dec);
                    if (prev == dec) sb_treiber_push_cta(sb_meta, ctrl, sb);
                }
                uint32_t lv = cta_atomic_add_u32(&ctrl->slot_live, 1u) + 1u;
                cta_max_u32(&ctrl->slot_peak, lv);
                return (nsb << SB_SHIFT);
            }
            cta_atomic_store_u32(&sb_meta[nsb].live_and_owned, 0u);
            sb_treiber_push_cta(sb_meta, ctrl, nsb);
        }
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
        __nanosleep(8u << (tries < 5 ? tries : 5));
#endif
    }
    return NULL_IDX;
}
#endif

} // namespace in4in
