// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 58 Track 58F
// `in4in_abi.cuh`: Hardware POD Structs, Constants, Endpoints & ABI Assertions (v0.9)
//
// 100% byte-offset identical to `in4in_gpu_slab_rs v0.8.6` (Track 57F) &
// `in4in_cuda_v03..v08` (Tracks 32J..56F), enforced at compile time via `static_assert`.
// =============================================================================
#pragma once

#ifdef __CUDACC__
#include <cuda_runtime.h>
#endif
#include <cstdint>
#include <cstddef>
#include <cstdio>
#include <cstdlib>
#ifdef _MSC_VER
#include <intrin.h>
#endif

#ifndef __CUDACC__
#ifndef __host__
#define __host__
#endif
#ifndef __device__
#define __device__
#endif
#ifndef __forceinline__
#define __forceinline__ inline
#endif
#ifndef __align__
#define __align__(n) alignas(n)
#endif
#endif

#ifdef __CUDACC__
#define CUDA_CHECK(call)                                                       \
    do {                                                                       \
        cudaError_t err__ = (call);                                            \
        if (err__ != cudaSuccess) {                                            \
            fprintf(stderr, "CUDA ERROR %s:%d: %s\n", __FILE__, __LINE__,      \
                    cudaGetErrorString(err__));                                \
            exit(1);                                                           \
        }                                                                      \
    } while (0)
#endif

#ifdef __CUDACC__
#define IN4IN_NOINLINE __noinline__
#else
#define IN4IN_NOINLINE
#endif

namespace in4in {

// =============================================================================
// Endpoint Encoding (exact parity with `layer0.rs`)
// =============================================================================

static constexpr uint32_t EP_UNLINKED  = 0u;
static constexpr uint32_t EP_ROOT      = 1u;
static constexpr uint32_t EP_SOCK_BASE = 2u; // 2..=5 -> Sock(0..=3)

__host__ __device__ __forceinline__ uint32_t ep_sock(uint32_t s) {
    return EP_SOCK_BASE + s;
}
__host__ __device__ __forceinline__ bool ep_is_sock(uint32_t ep) {
    return ep >= EP_SOCK_BASE && ep < (EP_SOCK_BASE + 4u);
}
__host__ __device__ __forceinline__ uint32_t ep_sock_id(uint32_t ep) {
    return ep - EP_SOCK_BASE;
}
__host__ __device__ __forceinline__ uint32_t ep_port(uint32_t nid, uint32_t slot) {
    return ((nid + 1u) << 3) | (slot & 7u);
}
__host__ __device__ __forceinline__ bool ep_is_port(uint32_t ep) {
    return ep >= 8u;
}
__host__ __device__ __forceinline__ uint32_t ep_node(uint32_t ep) {
    return (ep >> 3) - 1u;
}
__host__ __device__ __forceinline__ uint32_t ep_slot(uint32_t ep) {
    return ep & 7u;
}

// =============================================================================
// Layer-0 Slot Tags & Flags
// =============================================================================

static constexpr uint32_t TAG_FREE       = 0u;
static constexpr uint32_t TAG_LAM        = 1u;
static constexpr uint32_t TAG_APP        = 2u;
static constexpr uint32_t TAG_LAPP       = 3u;
static constexpr uint32_t TAG_FRC        = 4u;
static constexpr uint32_t TAG_NFRC_POS   = 5u;
static constexpr uint32_t TAG_NFRC_NEG   = 6u;
static constexpr uint32_t TAG_ERA_POS    = 7u;
static constexpr uint32_t TAG_ERA_NEG    = 8u;
static constexpr uint32_t TAG_DUP_POS    = 9u;
static constexpr uint32_t TAG_DUP_NEG    = 10u;
static constexpr uint32_t TAG_MGR_POS    = 11u;
static constexpr uint32_t TAG_MGR_NEG    = 12u;
static constexpr uint32_t TAG_WAIT_BETA  = 13u;
static constexpr uint32_t TAG_WAIT_PAIR  = 14u;
static constexpr uint32_t TAG_CLOSED_BOX = 15u;

static constexpr uint32_t L0_FLAG_POS          = 1u << 4;
static constexpr uint32_t L0_FLAG_LIVE         = 1u << 5;
static constexpr uint32_t L0_FLAG_NON_ID_BK    = 1u << 6;
static constexpr uint32_t L0_FLAG_DUP_SOLO     = 1u << 7;
static constexpr uint32_t L0_FLAG_RW_NON_ID    = 1u << 9;  // spare bit in 32B L0Slot: l0_rw[id] != RW_ID
static constexpr uint32_t L0_FLAG_BK_RW_NON_ID = 1u << 10; // spare bit in 32B L0Slot: l0_bk_rw[bkh] != RW_ID

__host__ __device__ __forceinline__ uint32_t slot_tag(uint32_t tf) {
    return tf & 0xFu;
}
__host__ __device__ __forceinline__ bool tag_is_core(uint32_t t) {
    return (t >= 1u && t <= 10u) || t == TAG_CLOSED_BOX;
}
__host__ __device__ __forceinline__ bool tag_is_mgr(uint32_t t) {
    return t == TAG_MGR_POS || t == TAG_MGR_NEG;
}
__host__ __device__ __forceinline__ bool tag_is_wait(uint32_t t) {
    return t == TAG_WAIT_BETA || t == TAG_WAIT_PAIR;
}
__host__ __device__ __forceinline__ bool tag_is_dup(uint32_t t) {
    return t == TAG_DUP_POS || t == TAG_DUP_NEG;
}
__host__ __device__ __forceinline__ bool tag_is_era(uint32_t t) {
    return t == TAG_ERA_POS || t == TAG_ERA_NEG;
}
__host__ __device__ __forceinline__ bool tag_principal_pol(uint32_t t) {
    return t == TAG_LAM || t == TAG_LAPP || t == TAG_NFRC_POS ||
           t == TAG_ERA_POS || t == TAG_DUP_POS || t == TAG_MGR_POS ||
           t == TAG_CLOSED_BOX;
}
__host__ __device__ __forceinline__ uint32_t tag_aux_arity(uint32_t t) {
    if (t == TAG_FREE || t == TAG_ERA_POS || t == TAG_ERA_NEG || t == TAG_CLOSED_BOX) return 0u;
    if (t == TAG_FRC || t == TAG_NFRC_POS || t == TAG_NFRC_NEG ||
        t == TAG_MGR_POS || t == TAG_MGR_NEG) return 1u;
    if (t == TAG_WAIT_BETA || t == TAG_WAIT_PAIR) return 4u;
    return 2u;
}
__host__ __device__ __forceinline__ bool tag_aux_pol(uint32_t t, uint32_t idx) {
    switch (t) {
        case TAG_LAM:      return idx == 0u;
        case TAG_APP:      return idx == 1u;
        case TAG_LAPP:     return false;
        case TAG_FRC:      return true;
        case TAG_NFRC_NEG: return true;
        case TAG_NFRC_POS: return false;
        case TAG_DUP_NEG:  return true;
        case TAG_DUP_POS:  return false;
        default:           return false;
    }
}

// =============================================================================
// Layer-1 Constants (Ropes, Bits, IO, CTL_MEMO, CTL_ERA)
// =============================================================================

static constexpr uint32_t ROPE_ID       = 0u;
static constexpr uint32_t ROPE_X0       = 1u;
static constexpr uint32_t ROPE_DEL0_FWD = 2u;

static constexpr uint32_t ROPE_KIND_ID     = 0u;
static constexpr uint32_t ROPE_KIND_BSHIFT = 1u;
static constexpr uint32_t ROPE_KIND_LIFT   = 2u;
static constexpr uint32_t ROPE_KIND_REV    = 3u;
static constexpr uint32_t ROPE_KIND_CAT    = 4u;
static constexpr uint32_t ROPE_KIND_POW    = 5u;
static constexpr uint32_t ROPE_FLAG_TOWARDS_B = 1u << 4;
static constexpr uint32_t ROPE_FLAG_HAS_POS   = 1u << 5;
static constexpr uint32_t ROPE_FLAG_HAS_NEG   = 1u << 6;
static constexpr uint32_t ROPE_POL_MASK       = ROPE_FLAG_HAS_POS | ROPE_FLAG_HAS_NEG;
static constexpr uint32_t ROPE_FLAG_STRIP_OFF  = 1u << 7;
static constexpr uint32_t ROPE_FLAG_SH_CLAMPED = 1u << 31;
static constexpr uint32_t ROPE_DEPTH_MASK      = 0x007FFFFFu;

// Track 33D / v0.8.0 O(1) leading-0 affine skip metadata packed into spare bits of 64B L1RopeSlot
static constexpr uint32_t LEAD0_NONE = 0xFFFFFFFFu;

__host__ __device__ __forceinline__ uint32_t pack_lead0(uint32_t pop0, uint32_t push0) {
    if (pop0 >= 0xFFFFu || push0 >= 0xFFFFu) return LEAD0_NONE;
    return (pop0 << 16) | push0;
}

__host__ __device__ __forceinline__ bool unpack_lead0(uint32_t packed, uint32_t& pop0, uint32_t& push0) {
    if (packed == LEAD0_NONE) return false;
    pop0 = packed >> 16;
    push0 = packed & 0xFFFFu;
    return true;
}

__host__ __device__ __forceinline__ void compose_lead0(
    uint32_t a1, uint32_t b1, uint32_t a2, uint32_t b2, uint32_t& out_a, uint32_t& out_b
) {
    if (a2 <= b1) {
        uint64_t s = static_cast<uint64_t>(b2) + static_cast<uint64_t>(b1 - a2);
        out_a = a1;
        out_b = (s > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(s);
    } else {
        uint64_t s = static_cast<uint64_t>(a1) + static_cast<uint64_t>(a2 - b1);
        out_a = (s > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(s);
        out_b = b2;
    }
}

__host__ __device__ __forceinline__ bool pow_lead0(
    uint32_t a, uint32_t b, uint64_t exp, uint32_t& out_a, uint32_t& out_b
) {
    if (exp == 0ULL) { out_a = 0u; out_b = 0u; return true; }
    if (a == b) { out_a = a; out_b = b; return true; }
    if (b > a) {
        uint64_t d = static_cast<uint64_t>(b - a);
        if (exp >= 0xFFFFULL || d >= 0xFFFFULL) return false;
        uint64_t tot = static_cast<uint64_t>(a) + d * exp;
        if (tot < 0xFFFFULL) { out_a = a; out_b = static_cast<uint32_t>(tot); return true; }
        return false;
    } else {
        uint64_t d = static_cast<uint64_t>(a - b);
        if (exp >= 0xFFFFULL || d >= 0xFFFFULL) return false;
        uint64_t tot = static_cast<uint64_t>(b) + d * exp;
        if (tot < 0xFFFFULL) { out_a = static_cast<uint32_t>(tot); out_b = b; return true; }
        return false;
    }
}

// v0.4 / v0.5 / v0.6 / v0.7 / v0.8 Proved-Sound Runtime Feature Flags (zero POD slab byte growth!)
static constexpr uint32_t V04_FLAG_BETA_COALESCED = 1u << 0;
static constexpr uint32_t V04_FLAG_BETA_UNCOND    = 1u << 1;
static constexpr uint32_t V04_FLAG_ORIG_COMM      = 1u << 2;
static constexpr uint32_t V04_FLAG_CUT64          = 1u << 3;
static constexpr uint32_t V04_FLAG_DYAD           = 1u << 4;
static constexpr uint32_t V05_FLAG_RANK_GRAMCUT   = 1u << 5;
static constexpr uint32_t V05_FLAG_GRAMCUT_Q      = 1u << 6;
static constexpr uint32_t V05_FLAG_AUDIT_GC       = 1u << 7;
static constexpr uint32_t V06_FLAG_RANGETABLE_DAG = 1u << 8;
static constexpr uint32_t V08_FLAG_AUDIT_ORIG_COMM = 1u << 9;
static constexpr uint32_t V10_FLAG_AUDIT_AINF      = 1u << 10;
static constexpr uint32_t V12_FLAG_DEMAND_WALK     = 1u << 11;
static constexpr uint32_t V14_FLAG_TOPDOWN_LCP        = 1u << 12; // 66C/67F1 zero-alloc top-down BitSlp LCP
static constexpr uint32_t V14_FLAG_FIXES_GE_ONE       = 1u << 13; // 67D certified FixesGeOne self-loop fast-path
static constexpr uint32_t V14_FLAG_COMB_ORBIT_JUMP    = 1u << 14; // 68B3 Highway #4 CombOrbitJump + ConjPow accelerator
static constexpr uint32_t V14_FLAG_AUDIT_FIXES_GE_ONE = 1u << 15; // Exact BitSlp oracle audit of FixesGeOne fast-path
static constexpr uint32_t V15_FLAG_PIECE_SLP          = 1u << 16; // 69B4/69F1 Highway #5 Multi-Nonterminal PieceSLP
static constexpr uint32_t V15_FLAG_JUMPPOW_DETLC      = 1u << 17; // 68C2 Unified JumpPowDetLC 4-way binary lifting
static constexpr uint32_t V16_FLAG_HIGHRAY_ORACLE     = 1u << 18; // 70B1 O(1) Potential-Band High-Ray Wire Oracle (`x >= R_ub => x + Delta`)
static constexpr uint32_t V16_FLAG_FIXED_GERM_JUMP    = 1u << 19; // 69G3 DetLC Contracting/Expanding Cell & Negative-Ray FixedGermJump + m-ary ConjPow
static constexpr uint32_t V16_FLAG_POT_TRACK          = 1u << 20; // 69G1/70B1 Exact uint16_t port potential phi(p) tracking (8B parallel L0PotSlot)
static constexpr uint32_t V16_FLAG_P0_R1_COLLAPSE     = 1u << 21; // 70C1 O(1) Metadata-Only P0_R1 Free-End Collapse (`phi(a)=0 || R_ub(w)<=1`)
static constexpr uint32_t V16_FLAG_BAND_SLP           = 1u << 22; // 69G2/70E1 Highway #6 BandSLP Multi-Band Lift-Tower Engine
static constexpr uint32_t V16_FLAG_AUDIT_POTBAND      = 1u << 23; // 69G1/70B1 Live on-GPU PotBandOK conservation-law audit
static constexpr uint32_t V17_FLAG_H8_MULTISLOT       = 1u << 24; // 71B1/71G1 Highway #8 Multi-Slot [s_lo, s_hi] BandSLP
static constexpr uint32_t V17_FLAG_DUALVIEW_H8        = 1u << 25; // 71B1/71G1 Budget-Dovetailed DualViewH8 (P0_R1 || M0)
static constexpr uint32_t V17_FLAG_CAUSAL_SHADOW      = 1u << 26; // PR #10 Shadow-Audited Causal Birth-Slot screen(p, q) (audit-only!)
static constexpr uint32_t V18_FLAG_H10_SLPROPE        = 1u << 27; // 72D1/72E1/73F1 Highway #10+ GPU AVL-SLPRope + Zero-Collision exact_eq_sub
static constexpr uint32_t V18_FLAG_H10_UF_COALESCE    = 1u << 28; // 72E1/73F1 Underflow-Coalesced SpineClause (2 clauses @ 2^k, k+1 @ dChainWord)
static constexpr uint32_t V18_FLAG_POS_SLICING        = 1u << 29; // 73F1 lambda_pos Polarized Renaming-Chain Slice Jump (O(1) / O(log L))

// Zero-overhead compile-time policy tag for production L0NetViewT (0 bytes in all 14 legacy kernels!)
struct NullCausalState {};
struct NullCausalPolicy {
    static constexpr bool ENABLED = false;
    using State = NullCausalState;
};

static constexpr uint32_t V04_MODE_BASELINE     = 0u;
static constexpr uint32_t V04_MODE_UNCOND       = V04_FLAG_BETA_UNCOND | V04_FLAG_ORIG_COMM | V04_FLAG_CUT64 | V04_FLAG_DYAD;
static constexpr uint32_t V04_MODE_SOUND        = V04_FLAG_BETA_COALESCED | V04_FLAG_ORIG_COMM | V04_FLAG_CUT64 | V04_FLAG_DYAD;
static constexpr uint32_t V05_MODE_SOUND        = V04_MODE_SOUND | V05_FLAG_RANK_GRAMCUT | V05_FLAG_GRAMCUT_Q;
static constexpr uint32_t V05_MODE_AUDIT        = V05_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V05_MODE_AUDIT_DIRECT = V05_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V06_MODE_SOUND        = V04_MODE_SOUND | V05_FLAG_RANK_GRAMCUT | V06_FLAG_RANGETABLE_DAG;
static constexpr uint32_t V06_MODE_AUDIT        = V06_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V06_MODE_AUDIT_DIRECT = V06_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V07_MODE_SOUND        = V06_MODE_SOUND;
static constexpr uint32_t V07_MODE_AUDIT        = V06_MODE_AUDIT;
static constexpr uint32_t V07_MODE_AUDIT_DIRECT = V06_MODE_AUDIT_DIRECT;
static constexpr uint32_t V08_MODE_SOUND        = V07_MODE_SOUND;
static constexpr uint32_t V08_MODE_AUDIT        = V08_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V08_MODE_AUDIT_DIRECT = V08_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V08_MODE_AUDIT_ORIG   = V08_MODE_SOUND | V08_FLAG_AUDIT_ORIG_COMM;
static constexpr uint32_t V08_MODE_AUDIT_FULL   = V08_MODE_SOUND | V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM;
static constexpr uint32_t V09_MODE_SOUND        = V08_MODE_SOUND;
static constexpr uint32_t V09_MODE_AUDIT        = V08_MODE_AUDIT;
static constexpr uint32_t V09_MODE_AUDIT_DIRECT = V08_MODE_AUDIT_DIRECT;
static constexpr uint32_t V09_MODE_AUDIT_ORIG   = V08_MODE_AUDIT_ORIG;
static constexpr uint32_t V09_MODE_AUDIT_FULL   = V08_MODE_AUDIT_FULL;
static constexpr uint32_t V10_MODE_SOUND        = V09_MODE_SOUND;
static constexpr uint32_t V10_MODE_AUDIT        = V09_MODE_AUDIT;
static constexpr uint32_t V10_MODE_AUDIT_DIRECT = V09_MODE_AUDIT_DIRECT;
static constexpr uint32_t V10_MODE_AUDIT_AINF   = V10_MODE_SOUND | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V10_MODE_AUDIT_ORIG   = V09_MODE_AUDIT_ORIG | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V10_MODE_AUDIT_FULL   = V09_MODE_AUDIT_FULL | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V11_MODE_SOUND        = V10_MODE_SOUND;
static constexpr uint32_t V11_MODE_AUDIT        = V10_MODE_AUDIT;
static constexpr uint32_t V11_MODE_AUDIT_DIRECT = V10_MODE_AUDIT_DIRECT;
static constexpr uint32_t V11_MODE_AUDIT_AINF   = V10_MODE_AUDIT_AINF;
static constexpr uint32_t V11_MODE_AUDIT_ORIG   = V10_MODE_AUDIT_ORIG;
static constexpr uint32_t V11_MODE_AUDIT_FULL   = V10_MODE_AUDIT_FULL;
static constexpr uint32_t V12_MODE_SOUND        = V11_MODE_SOUND;
static constexpr uint32_t V12_MODE_AUDIT        = V11_MODE_AUDIT;
static constexpr uint32_t V12_MODE_AUDIT_DIRECT = V11_MODE_AUDIT_DIRECT;
static constexpr uint32_t V12_MODE_AUDIT_AINF   = V11_MODE_AUDIT_AINF;
static constexpr uint32_t V12_MODE_AUDIT_ORIG   = V11_MODE_AUDIT_ORIG;
static constexpr uint32_t V12_MODE_AUDIT_FULL   = V11_MODE_AUDIT_FULL;
static constexpr uint32_t V13_MODE_SOUND        = V12_MODE_SOUND;
static constexpr uint32_t V13_MODE_AUDIT_AINF   = V12_MODE_AUDIT_AINF;
static constexpr uint32_t V14_MODE_SOUND        = V12_MODE_SOUND | V14_FLAG_TOPDOWN_LCP | V14_FLAG_FIXES_GE_ONE | V14_FLAG_COMB_ORBIT_JUMP;
static constexpr uint32_t V14_MODE_AUDIT        = V14_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V14_MODE_AUDIT_DIRECT = V14_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V14_MODE_AUDIT_AINF   = V14_MODE_SOUND | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V14_MODE_AUDIT_ORIG   = V14_MODE_SOUND | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V14_MODE_AUDIT_FULL   = V14_MODE_SOUND | V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF | V14_FLAG_AUDIT_FIXES_GE_ONE;
static constexpr uint32_t V15_MODE_SOUND        = V14_MODE_SOUND | V15_FLAG_PIECE_SLP | V15_FLAG_JUMPPOW_DETLC;
static constexpr uint32_t V15_MODE_AUDIT        = V15_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V15_MODE_AUDIT_DIRECT = V15_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V15_MODE_AUDIT_AINF   = V15_MODE_SOUND | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V15_MODE_AUDIT_ORIG   = V15_MODE_SOUND | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V15_MODE_AUDIT_FULL   = V15_MODE_SOUND | V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF | V14_FLAG_AUDIT_FIXES_GE_ONE;
static constexpr uint32_t V16_MODE_SOUND        = V15_MODE_SOUND | V16_FLAG_HIGHRAY_ORACLE | V16_FLAG_FIXED_GERM_JUMP | V16_FLAG_BAND_SLP;
static constexpr uint32_t V16_MODE_AUDIT        = V16_MODE_SOUND | V05_FLAG_AUDIT_GC;
static constexpr uint32_t V16_MODE_AUDIT_DIRECT = V16_MODE_AUDIT & ~V04_FLAG_CUT64;
static constexpr uint32_t V16_MODE_AUDIT_AINF   = V16_MODE_SOUND | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V16_MODE_AUDIT_ORIG   = V16_MODE_SOUND | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF;
static constexpr uint32_t V16_MODE_AUDIT_FULL   = V16_MODE_SOUND | V05_FLAG_AUDIT_GC | V08_FLAG_AUDIT_ORIG_COMM | V10_FLAG_AUDIT_AINF | V14_FLAG_AUDIT_FIXES_GE_ONE;
static constexpr uint32_t V16_MODE_POT_BASE_RT  = V16_MODE_SOUND | V16_FLAG_POT_TRACK | V16_FLAG_AUDIT_POTBAND;
static constexpr uint32_t V16_MODE_P0_R1_RT     = V16_MODE_SOUND | V16_FLAG_POT_TRACK | V16_FLAG_P0_R1_COLLAPSE | V16_FLAG_AUDIT_POTBAND;
static constexpr uint32_t V16_MODE_P0_R1_BF     = V04_MODE_UNCOND | V16_FLAG_HIGHRAY_ORACLE | V16_FLAG_FIXED_GERM_JUMP | V16_FLAG_POT_TRACK | V16_FLAG_P0_R1_COLLAPSE | V16_FLAG_AUDIT_POTBAND;
static constexpr uint32_t V16_MODE_NB_BASE      = V04_MODE_BASELINE | V05_FLAG_RANK_GRAMCUT | V06_FLAG_RANGETABLE_DAG | V16_FLAG_POT_TRACK | V16_FLAG_AUDIT_POTBAND;
static constexpr uint32_t V16_MODE_NB_ORACLE    = V16_MODE_NB_BASE | V16_FLAG_HIGHRAY_ORACLE | V16_FLAG_FIXED_GERM_JUMP;
static constexpr uint32_t V17_MODE_SOUND        = V16_MODE_SOUND | V17_FLAG_H8_MULTISLOT;
static constexpr uint32_t V17_MODE_DUALVIEW     = V16_MODE_P0_R1_RT | V17_FLAG_H8_MULTISLOT | V17_FLAG_DUALVIEW_H8;
static constexpr uint32_t V18_MODE_SOUND        = V17_MODE_SOUND | V18_FLAG_H10_SLPROPE | V18_FLAG_H10_UF_COALESCE | V18_FLAG_POS_SLICING;

__host__ __device__ __forceinline__ bool checked_add_i32(int32_t a, int32_t b, int32_t& out) {
    int64_t s = static_cast<int64_t>(a) + static_cast<int64_t>(b);
    if (s < -2147483648LL || s > 2147483647LL) return false;
    out = static_cast<int32_t>(s);
    return true;
}

__host__ __device__ __forceinline__ int32_t saturating_add_i32(int32_t a, int32_t b) {
    int64_t s = static_cast<int64_t>(a) + static_cast<int64_t>(b);
    if (s > 2147483647LL) return 2147483647;
    if (s < -2147483648LL) return (-2147483647 - 1);
    return static_cast<int32_t>(s);
}

__host__ __device__ __forceinline__ int32_t saturating_sub_i32(int32_t a, int32_t b) {
    int64_t s = static_cast<int64_t>(a) - static_cast<int64_t>(b);
    if (s > 2147483647LL) return 2147483647;
    if (s < -2147483648LL) return (-2147483647 - 1);
    return static_cast<int32_t>(s);
}

static constexpr uint32_t LCP_MODE_OFF               = 0u;
static constexpr uint32_t LCP_MODE_LAZY              = 1u;
static constexpr uint32_t LCP_MODE_ALWAYS            = 2u;
static constexpr uint32_t LCP_SCRATCH_CAP            = 8192u;
static constexpr uint32_t LCP_ACTIVE_PROBE_STEPS     = 256u;
static constexpr uint32_t LCP_CANCEL_MAX_STEPS       = 131072u;
static constexpr uint64_t LCP_POW_UNROLL_CAP         = 8ULL;
static constexpr uint32_t LCP_EXP_BIT_DISENGAGE_BITS = 24u;

static constexpr int32_t  INF_I32            = 1000000000;
static constexpr uint32_t UNF_CAP_U32        = 1000000000u;
static constexpr uint32_t SHORTCUT_MIN_DEPTH = 6u;
static constexpr uint32_t ZLEAF_LZ_BUCKET    = 0xFFFFFFFFu;

static constexpr uint32_t BIT_EMPTY = 0u;
static constexpr uint32_t BIT_ZERO  = 1u;
static constexpr uint32_t BIT_ONE   = 2u;

static constexpr uint32_t BIT_KIND_EMPTY = 0u;
static constexpr uint32_t BIT_KIND_LIT   = 1u;
static constexpr uint32_t BIT_KIND_ZEROS = 2u;
static constexpr uint32_t BIT_KIND_REP   = 3u;
static constexpr uint32_t BIT_KIND_CAT   = 4u;

static constexpr uint32_t BIT_FLAG_BIG_LEN   = 1u << 12;
static constexpr uint32_t BIT_FLAG_ALL_ZEROS = 1u << 13;
static constexpr uint32_t BIT_FLAG_ALL_ONES  = 1u << 14;
static constexpr uint32_t BIT_FLAG_BIG_COUNT = 1u << 15;

static constexpr uint32_t IO_OP_EMPTY     = 0u;
static constexpr uint32_t IO_OP_PAIR_REQ  = 1u;
static constexpr uint32_t IO_OP_BETA_REQ  = 2u;
static constexpr uint32_t IO_OP_ACK_TRUE  = 3u;
static constexpr uint32_t IO_OP_ACK_FALSE = 4u;
static constexpr uint32_t IO_OP_SHUTDOWN  = 5u;

static constexpr uint64_t MEMO_EMPTY      = 0ULL;
static constexpr uint64_t MEMO_TOMB       = 1ULL;
static constexpr uint32_t MEMO_UNINTERNED = 0xFFFFFFFFu;
static constexpr uint32_t MEMO_MAX_PROBE  = 64u;
static constexpr uint32_t NULL_IDX        = 0xFFFFFFFFu;

static constexpr uint32_t ERA_TAG_ROPE    = 1u;
static constexpr uint32_t ERA_TAG_BIT     = 2u;
static constexpr uint32_t ERA_TAG_BIGLIMB = 3u;

static constexpr uint32_t SB_SLOTS        = 32u; // 32 x 32B L0Slots = 1024B = 8 x 128B cache lines
static constexpr uint32_t SB_SHIFT        = 5u;
static constexpr uint32_t SB_MASK         = 31u;

// =============================================================================
// Exact 32B / 64B / 8B Hardware POD Structs (100% ABI Parity!)
// =============================================================================

struct __align__(16) L0Slot {
    uint32_t tag_flags;   // @0
    uint32_t ports[3];    // @4..16
    uint32_t bk_handle;   // @16
    uint32_t aux;         // @20
    uint32_t aux2;        // @24
    uint32_t meta;        // @28

    __host__ __device__ __forceinline__ uint32_t tag() const { return tag_flags & 0xFu; }
    __host__ __device__ __forceinline__ bool is_live() const { return (tag_flags & L0_FLAG_LIVE) != 0u; }
    __host__ __device__ __forceinline__ bool is_pos() const { return (tag_flags & L0_FLAG_POS) != 0u; }
    __host__ __device__ __forceinline__ bool is_solo() const { return (tag_flags & L0_FLAG_DUP_SOLO) != 0u; }

    __host__ __device__ __forceinline__ uint32_t get_port(uint32_t s) const {
        if (tag_is_wait(tag())) {
            if (s == 1u) return ports[1];
            if (s == 2u) return ports[2];
            if (s == 3u) return ports[0];
            if (s == 4u) return aux;
            return EP_UNLINKED;
        }
        return (s < 3u) ? ports[s] : EP_UNLINKED;
    }

    __host__ __device__ __forceinline__ void set_port(uint32_t s, uint32_t ep) {
        if (tag_is_wait(tag())) {
            if (s == 1u) ports[1] = ep;
            else if (s == 2u) ports[2] = ep;
            else if (s == 3u) ports[0] = ep;
            else if (s == 4u) aux = ep;
        } else if (s < 3u) {
            ports[s] = ep;
        }
    }
};

struct __align__(16) L0BkSlot {
    uint32_t w[8];        // @0..32
};

struct __align__(16) IOMsg {
    uint32_t op_flags;    // @0
    uint32_t wait_slot;   // @4
    uint32_t arg0_rope;   // @8
    uint32_t arg1_rope;   // @12
    uint32_t epoch_seq;   // @16
    uint32_t src_lane;    // @20
    uint32_t aux0;        // @24
    uint32_t aux1;        // @28
};

struct __align__(16) L1RopeSlot {
    uint32_t kind_depth;    // @0
    uint32_t left_idx;      // @4
    uint32_t right_idx;     // @8
    int32_t  m_or_d;        // @12
    uint32_t k_or_exp_lo;   // @16
    uint32_t exp_hi_or_unf; // @20
    int32_t  lo;            // @24
    int32_t  ts;            // @28
    int32_t  sh;            // @32
    uint32_t rc;            // @36
    uint32_t shortcut_idx;  // @40
    uint32_t base_pt_idx;   // @44
    uint32_t memo_head;     // @48
    uint32_t memo_bucket;   // @52
    uint64_t hash;          // @56
};

struct __align__(16) L1BitSlot {
    uint32_t kind_flags;    // @0
    uint32_t rc;            // @4
    uint32_t left_idx;      // @8
    uint32_t right_idx;     // @12
    uint64_t len_lo;        // @16
    uint64_t len_hi;        // @24
    uint64_t h1;            // @32
    uint64_t h2;            // @40
    uint64_t head64;        // @48
    uint64_t val_or_cnt;    // @56
};

struct __align__(16) L1BitAuxSlot {
    uint64_t p1;            // @0
    uint64_t p2;            // @8
    uint64_t lz;            // @16
    uint64_t lo;            // @24
    uint64_t tz;            // @32
    uint64_t to;            // @40
    uint32_t big_mask;      // @48
    uint32_t memo_bucket;   // @52
    uint64_t uid;           // @56
};

struct __align__(16) BigLimbSlot {
    uint32_t rc;            // @0
    uint32_t next_idx;      // @4
    uint32_t meta;          // @8
    uint32_t bit_len;       // @12
    uint64_t limbs[6];      // @16..64
};

struct __align__(16) ZEntrySlot {
    uint32_t next_idx;      // @0
    int32_t  s_in_rev;      // @4
    int32_t  s_out;         // @8
    uint32_t full_pop_bit;  // @12
    uint32_t push_bit;      // @16
    uint32_t key_next_idx;  // @20
    uint64_t pop_head64;    // @24
};

struct __align__(8) BasePtSlot {
    int32_t  s_out;         // @0
    uint32_t bit_idx;       // @4
};

// Track 70J1 (`v16`): Compact 8B parallel port-potential side-array (`+0 B` to `L0Slot`!)
struct __align__(8) L0PotSlot {
    uint16_t p[3];          // @0..6: phi(nid, 0), phi(nid, 1), phi(nid, 2)
    uint16_t src;           // @6..8: DUP_POS/DUP_NEG phi_src(nid), MGR phi_mid, WAIT s_B
};
static_assert(sizeof(L0PotSlot) == 8, "L0PotSlot must be 8B");

__host__ __device__ __forceinline__ bool tag_is_free_end(uint32_t tag, uint32_t slot) {
    return (tag == TAG_APP  && (slot == 0u || slot == 1u)) ||
           (tag == TAG_LAPP && (slot == 1u || slot == 2u)) ||
           (tag == TAG_LAM  && slot == 2u);
}

struct ActivePair {
    uint32_t pos_id;
    uint32_t neg_id;
};

struct __align__(16) GpuRingCell {
    uint64_t seq;
    uint32_t pad0;
    uint32_t pad1;
    IOMsg    msg; // 32B
};

struct GpuRingCtrl {
    uint64_t enq_pos;
    uint64_t deq_pos;
    uint32_t mask;
    uint32_t pushed;
    uint32_t popped;
    uint32_t ack_true;
    uint32_t ack_false;
    uint32_t pad0;
};

// Compile-Time 100% ABI Layout Enforcement (Rust `in4in_gpu_slab_rs v0.2` <-> CUDA)
static_assert(sizeof(L0Slot)       == 32, "L0Slot must be 32B");
static_assert(sizeof(L0BkSlot)     == 32, "L0BkSlot must be 32B");
static_assert(sizeof(IOMsg)        == 32, "IOMsg must be 32B");
static_assert(sizeof(L1RopeSlot)   == 64, "L1RopeSlot must be 64B");
static_assert(sizeof(L1BitSlot)    == 64, "L1BitSlot must be 64B");
static_assert(sizeof(L1BitAuxSlot) == 64, "L1BitAuxSlot must be 64B");
static_assert(sizeof(BigLimbSlot)  == 64, "BigLimbSlot must be 64B");
static_assert(sizeof(ZEntrySlot)   == 32, "ZEntrySlot must be 32B");
static_assert(sizeof(BasePtSlot)   ==  8, "BasePtSlot must be 8B");

static_assert(offsetof(L0Slot, ports)           ==  4, "L0Slot.ports offset");
static_assert(offsetof(L0Slot, bk_handle)       == 16, "L0Slot.bk_handle offset");
static_assert(offsetof(L0Slot, meta)            == 28, "L0Slot.meta offset");
static_assert(offsetof(L1RopeSlot, rc)          == 36, "L1RopeSlot.rc offset");
static_assert(offsetof(L1RopeSlot, hash)        == 56, "L1RopeSlot.hash offset");
static_assert(offsetof(L1BitSlot, len_lo)       == 16, "L1BitSlot.len_lo offset");
static_assert(offsetof(L1BitSlot, val_or_cnt)   == 56, "L1BitSlot.val_or_cnt offset");
static_assert(offsetof(L1BitAuxSlot, uid)       == 56, "L1BitAuxSlot.uid offset");
static_assert(offsetof(BigLimbSlot, limbs)      == 16, "BigLimbSlot.limbs offset");
static_assert(offsetof(ZEntrySlot, key_next_idx)== 20, "ZEntrySlot.key_next_idx offset");
static_assert(offsetof(ZEntrySlot, pop_head64)  == 24, "ZEntrySlot.pop_head64 offset");
static_assert(offsetof(IOMsg, epoch_seq)        == 16, "IOMsg.epoch_seq offset");

// =============================================================================
// Hashing & Atomic Helpers
// =============================================================================

static constexpr uint64_t FX_K = 0x517cc1b727220a95ULL;

__host__ __device__ __forceinline__ uint64_t mix64(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__host__ __device__ __forceinline__ uint64_t rotl64(uint64_t x, uint32_t r) {
    return (x << r) | (x >> (64u - r));
}

__host__ __device__ __forceinline__ uint64_t pack_memo_entry(uint64_t hash, uint32_t slot_idx) {
    uint32_t fp = static_cast<uint32_t>(hash >> 32) | 2u;
    return (static_cast<uint64_t>(fp) << 32) | static_cast<uint64_t>(slot_idx);
}

__host__ __device__ __forceinline__ uint32_t memo_entry_fp(uint64_t hash) {
    return static_cast<uint32_t>(hash >> 32) | 2u;
}

__host__ __device__ __forceinline__ uint64_t mask_high_bits(uint32_t len) {
    if (len == 0u) return 0ULL;
    if (len >= 64u) return ~0ULL;
    return (~0ULL) << (64u - len);
}

__host__ __device__ __forceinline__ uint32_t clz64_portable(uint64_t x) {
    if (x == 0ULL) return 64u;
#ifdef __CUDA_ARCH__
    return static_cast<uint32_t>(__clzll(static_cast<long long>(x)));
#elif defined(_MSC_VER)
    unsigned long idx = 0;
    _BitScanReverse64(&idx, x);
    return 63u - static_cast<uint32_t>(idx);
#else
    return static_cast<uint32_t>(__builtin_clzll(x));
#endif
}

__host__ __device__ __forceinline__ uint32_t ctz64_portable(uint64_t x) {
    if (x == 0ULL) return 64u;
#ifdef __CUDA_ARCH__
    return static_cast<uint32_t>(__ffsll(static_cast<long long>(x)) - 1);
#elif defined(_MSC_VER)
    unsigned long idx = 0;
    _BitScanForward64(&idx, x);
    return static_cast<uint32_t>(idx);
#else
    return static_cast<uint32_t>(__builtin_ctzll(x));
#endif
}

// Host/Device unified atomic wrappers (so identical L1 code runs on GPU AND CPU golden reference!)
// On SM 8.9 (Ada Lovelace), native PTX `ld.acquire.gpu` / `st.release.gpu` provide 100% L2-coherent
// acquire-release semantics across all 58 SMs without blocking the L2 atomic RMW pipeline!
__host__ __device__ __forceinline__ uint32_t hd_atomic_load_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.acquire.gpu.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_load_rlx_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.relaxed.gpu.u32 %0, [%1];" : "=r"(v) : "l"(p));
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void hd_atomic_store_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    asm volatile("st.release.gpu.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_add_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    return atomicAdd(p, v);
#else
    uint32_t old = *p;
    *p = old + v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_sub_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    return atomicSub(p, v);
#else
    uint32_t old = *p;
    *p = old - v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_cas_u32(uint32_t* p, uint32_t cmp, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicCAS(p, cmp, val);
#else
    uint32_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_exch_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicExch(p, val);
#else
    uint32_t old = *p;
    *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t hd_atomic_or_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicOr(p, val);
#else
    uint32_t old = *p;
    *p = old | val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t hd_atomic_load_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    uint64_t v;
    asm volatile("ld.acquire.gpu.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void hd_atomic_store_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    asm volatile("st.release.gpu.u64 [%0], %1;" :: "l"(p), "l"(v) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint64_t hd_atomic_add_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(atomicAdd(reinterpret_cast<unsigned long long*>(p), static_cast<unsigned long long>(v)));
#else
    uint64_t old = *p;
    *p = old + v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t hd_atomic_cas_u64(uint64_t* p, uint64_t cmp, uint64_t val) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(atomicCAS(reinterpret_cast<unsigned long long*>(p),
                                           static_cast<unsigned long long>(cmp),
                                           static_cast<unsigned long long>(val)));
#else
    uint64_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ void hd_fence() {
#ifdef __CUDA_ARCH__
    __threadfence();
#endif
}

__host__ __device__ __forceinline__ void hd_max_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    atomicMax(p, v);
#else
    if (v > *p) *p = v;
#endif
}

// =============================================================================
// SM 8.9 (Ada) Single-CTA Scope Synchronization & L1-Cached (`__ldca`) Loads
// Used exclusively inside strictly single-CTA (`<<<1, 32>>>` / `<<<1, 1>>>`)
// full-device engine kernels (`L0NetView`, `L1StoreView`, `BitSlabView`,
// `BigLimbSlab`). Multi-CTA kernels remain on GPU-scope `hd_atomic_*`.
// =============================================================================

__host__ __device__ __forceinline__ uint32_t cta_atomic_load_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.acquire.cta.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_load_rlx_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.relaxed.cta.u32 %0, [%1];" : "=r"(v) : "l"(p));
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void cta_atomic_store_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    asm volatile("st.release.cta.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_add_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    return atomicAdd_block(p, v);
#else
    uint32_t old = *p;
    *p = old + v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_sub_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    return atomicSub_block(p, v);
#else
    uint32_t old = *p;
    *p = old - v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_cas_u32(uint32_t* p, uint32_t cmp, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicCAS_block(p, cmp, val);
#else
    uint32_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_exch_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicExch_block(p, val);
#else
    uint32_t old = *p;
    *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_atomic_or_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicOr_block(p, val);
#else
    uint32_t old = *p;
    *p = old | val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t cta_atomic_load_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v;
    asm volatile("ld.acquire.cta.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
    return static_cast<uint64_t>(v);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint64_t cta_atomic_load_rlx_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v;
    asm volatile("ld.relaxed.cta.u64 %0, [%1];" : "=l"(v) : "l"(p));
    return static_cast<uint64_t>(v);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void cta_atomic_store_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    unsigned long long vv = static_cast<unsigned long long>(v);
    asm volatile("st.release.cta.u64 [%0], %1;" :: "l"(p), "l"(vv) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint64_t cta_atomic_add_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(atomicAdd_block(reinterpret_cast<unsigned long long*>(p), static_cast<unsigned long long>(v)));
#else
    uint64_t old = *p;
    *p = old + v;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t cta_atomic_cas_u64(uint64_t* p, uint64_t cmp, uint64_t val) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(atomicCAS_block(reinterpret_cast<unsigned long long*>(p),
                                                 static_cast<unsigned long long>(cmp),
                                                 static_cast<unsigned long long>(val)));
#else
    uint64_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ void cta_fence() {
#ifdef __CUDA_ARCH__
    __threadfence_block();
#endif
}

__host__ __device__ __forceinline__ void cta_max_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    if (v > cta_atomic_load_rlx_u32(p)) atomicMax_block(p, v);
#else
    if (v > *p) *p = v;
#endif
}

__host__ __device__ __forceinline__ uint32_t cta_ld_ca_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ int32_t cta_ld_ca_i32(const int32_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint64_t cta_ld_ca_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(__ldca(reinterpret_cast<const unsigned long long*>(p)));
#else
    return *p;
#endif
}

} // namespace in4in
