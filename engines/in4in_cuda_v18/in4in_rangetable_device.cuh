// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 56 Track 56F
// `in4in_rangetable_device.cuh`: Stackless Fixed-Slab CUDA Device + Host
//                                `RankWordDAG` (`max_ts + 1` + 64-bit `RwAff`
//                                + Zero-Load 8-Bit `RwNodeSlot::aff_flags`) &
//                                Proved-Sound Compressed `RangeTable_DAG`
//                                (`DagRopeSlot=64B`, `DagJumpNode=32B` left-spine
//                                 binary-lifting, 8B Packed `RtHeadSlot`
//                                 `epoch:12|head20:20|sym_mask32:32`,
//                                 32B zero-load fast-reject `RtRecSlot`,
//                                 direct root-miss expansion, lazy 0-sentinel
//                                 `canon_parent`, 61-bit Mersenne hash) (v0.8)
//
// Mathematical Soundness Grounding (100% Machine-Checked Lean 4.24.0):
//   - Track 50C (`CompressedRangeTableDAG.lean`, 160 theorems, 0 external imports):
//     `evalRope_cat_of_valid`, `flattenRope_ropeDropPrefix`, `ropeCharAt_eq_flatten`,
//     `ropeCanonicalCmp_eq_cmpStack`, `theorem_compTopAffRec_exact`,
//     `theorem_compZAffRec_exact`, `theorem_compRope_range_compose_exact`,
//     `theorem_compressed_rangetable_zero_maxp_blowup`,
//     `theorem_disjoint_compRangeTable_wrange_eq_wext`,
//     `theorem_rangetable_dag_near_linear_of_const_wext`.
//   - Track 48C (`CanonicalQuotientGramCut.lean`):
//     `theorem_top_affine_shift_exact`, `theorem_zero_run_affine_shift_exact`.
//   - Track 47C (`LocalRankSoundnessAndGramCut.lean`):
//     `theorem_maxTs_beta_high_ray_exact`, `theorem_maxTs_ln_high_ray_exact`,
//     `onlineRankReuse_preserves_all_PN_trichotomies`.
//
// GPU Engineering Invariants:
//   - 0 bytes added to ANY of the 11 existing GPU POD structs!
//   - Power-of-2 fixed-slab POD structs (`static_assert` verified!):
//     `RwNodeSlot=16B`, `RwAffSlot=32B` (64-bit `AFF_LIMIT=10^18`), `DagRopeSlot=64B`,
//     `DagJumpNode=32B`, `RtHeadSlot=8B` (`epoch:12|head20:20|sym_mask32:32`), `RtRecSlot=32B`,
//     `DagEqMemoSlot=64B`, `ZeroEvalSlot=16B`, `GcEpochSlot=8B`, `GcK1MemoSlot=32B`,
//     `GcWordOrdSlot=16B`, `L0RwSlot=8B`, `L0BkRwSlot=32B`.
//   - ZERO dynamic device `malloc`, ZERO recursion (100% iterative fixed-depth stacks
//     in VRAM `RtDagScratch`), ZERO `__uint128_t` (MSVC + CUDA clean), strict O(1)
//     epoch resets, SM 8.9 CTA-scoped sync + L1-cached (`__ldca`) loads!
// =============================================================================
#pragma once

#include <cstring>
#include "in4in_biglimb.cuh"

namespace in4in {

// =============================================================================
// SM 8.9 (Ada) CTA-Scoped Synchronization & L1-Cached (`__ldca`) Load Helpers
// =============================================================================

__host__ __device__ __forceinline__ void gc_fence_cta() {
#ifdef __CUDA_ARCH__
    __threadfence_block();
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_ld_rlx_cta_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    uint32_t v;
    asm volatile("ld.relaxed.cta.u32 %0, [%1];" : "=r"(v) : "l"(p));
    return v;
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void gc_st_rel_cta_u32(uint32_t* p, uint32_t v) {
#ifdef __CUDA_ARCH__
    asm volatile("st.release.cta.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_cas_cta_u32(uint32_t* p, uint32_t cmp, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicCAS_block(p, cmp, val);
#else
    uint32_t old = *p;
    if (old == cmp) *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_exch_cta_u32(uint32_t* p, uint32_t val) {
#ifdef __CUDA_ARCH__
    return atomicExch_block(p, val);
#else
    uint32_t old = *p;
    *p = val;
    return old;
#endif
}

__host__ __device__ __forceinline__ uint64_t gc_ld_acq_cta_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v;
    asm volatile("ld.acquire.cta.u64 %0, [%1];" : "=l"(v) : "l"(p) : "memory");
    return static_cast<uint64_t>(v);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ void gc_st_rel_cta_u64(uint64_t* p, uint64_t v) {
#ifdef __CUDA_ARCH__
    unsigned long long vv = static_cast<unsigned long long>(v);
    asm volatile("st.release.cta.u64 [%0], %1;" :: "l"(p), "l"(vv) : "memory");
#else
    *p = v;
#endif
}

__host__ __device__ __forceinline__ uint16_t gc_ld_ca_u16(const uint16_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint32_t gc_ld_ca_u32(const uint32_t* p) {
#ifdef __CUDA_ARCH__
    return __ldca(p);
#else
    return *p;
#endif
}

__host__ __device__ __forceinline__ uint64_t gc_ld_ca_u64(const uint64_t* p) {
#ifdef __CUDA_ARCH__
    return static_cast<uint64_t>(__ldca(reinterpret_cast<const unsigned long long*>(p)));
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_8(const T* p) {
#ifdef __CUDA_ARCH__
    unsigned long long v = __ldca(reinterpret_cast<const unsigned long long*>(p));
    T out;
    memcpy(&out, &v, 8);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_16(const T* p) {
#ifdef __CUDA_ARCH__
    uint4 v = __ldca(reinterpret_cast<const uint4*>(p));
    T out;
    memcpy(&out, &v, 16);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_32(const T* p) {
#ifdef __CUDA_ARCH__
    const uint4* q = reinterpret_cast<const uint4*>(p);
    uint4 v0 = __ldca(q);
    uint4 v1 = __ldca(q + 1);
    T out;
    memcpy(reinterpret_cast<char*>(&out),      &v0, 16);
    memcpy(reinterpret_cast<char*>(&out) + 16, &v1, 16);
    return out;
#else
    return *p;
#endif
}

template <typename T>
__host__ __device__ __forceinline__ T gc_ld_ca_64(const T* p) {
#ifdef __CUDA_ARCH__
    const uint4* q = reinterpret_cast<const uint4*>(p);
    uint4 v0 = __ldca(q);
    uint4 v1 = __ldca(q + 1);
    uint4 v2 = __ldca(q + 2);
    uint4 v3 = __ldca(q + 3);
    T out;
    memcpy(reinterpret_cast<char*>(&out),      &v0, 16);
    memcpy(reinterpret_cast<char*>(&out) + 16, &v1, 16);
    memcpy(reinterpret_cast<char*>(&out) + 32, &v2, 16);
    memcpy(reinterpret_cast<char*>(&out) + 48, &v3, 16);
    return out;
#else
    return *p;
#endif
}

// =============================================================================
// 61-Bit Mersenne Rolling-Hash Precomputed Constant Tables (B1 = 1315423911, P1 = 2^61 - 1)
// Device: __constant__ (L1 constant cache, 1-cycle broadcast); Host: static constexpr.
// =============================================================================

#define RT_POW_B1_INIT { \
    0x000000004e67c6a7ULL, 0x1803671f3888c0f1ULL, 0x1087e0e078733855ULL, 0x1713af43637b8d9eULL, \
    0x1f0b47ea571cc9d0ULL, 0x0c34c3f8401a8a79ULL, 0x103dd268b27ffe73ULL, 0x0cf5f11ea82a6b72ULL, \
    0x14295dd74ae53b44ULL, 0x187e32850ddfeb58ULL, 0x00b8a8a88809c739ULL, 0x0c8ed87338152721ULL, \
    0x06dbba81021bbf4eULL, 0x0ae4e15086fe7fe7ULL, 0x0640db2b24a2f200ULL, 0x1f405d69e42a6628ULL, \
    0x06e1a040d0379265ULL, 0x0f269f655b2ae5abULL, 0x198b8d726c50986dULL, 0x12465aa9a3667c6bULL, \
    0x160aed6a2297bb7bULL, 0x1440b1c493baae24ULL, 0x0eb9bc3f8148934bULL, 0x18859ab347c03d1dULL, \
    0x176522ad99dd1df6ULL, 0x168084c564db5c03ULL, 0x0f0d8b2ea2e9e322ULL, 0x04ea1d9571665ec4ULL, \
    0x03ef78f6d0922e5eULL, 0x16570240a2c766beULL, 0x158be0067c0fd56fULL, 0x0d6b9263187941ffULL, \
    0x1631ad975c511ebbULL, 0x038002344a300166ULL, 0x0367f3baeea353aaULL, 0x03c7362f0e55d44cULL, \
    0x107bb63a12376f72ULL, 0x14ea03d419d880f7ULL, 0x0d6e97833e85d093ULL, 0x1a3d50baad287e31ULL, \
    0x0fb3d8d5d443df9dULL, 0x158e15ace40385adULL, 0x00313bf3e83606fdULL, 0x1d46261f8e36a6daULL, \
    0x17c58c70d1f3c009ULL, 0x190484f29667a862ULL, 0x149c1cf2359cde64ULL, 0x0f9ac70e49cf6da3ULL, \
    0x0e2363ab9780d576ULL, 0x1162caa4be5b0889ULL, 0x1ffc8cdfac40b357ULL, 0x1607b5079de45cb5ULL, \
    0x0c078416f287d752ULL, 0x062c5218f6c43485ULL, 0x0f35946c063e8082ULL, 0x02884fd433922ff4ULL, \
    0x118ee557cc995ef3ULL, 0x1cd8642709f9b1eeULL, 0x091a0f1ff296c980ULL, 0x0299f881541f59b2ULL, \
    0x1fffffffb1983958ULL, 0x1803671f3888c0f1ULL, 0x1087e0e078733855ULL, 0x1713af43637b8d9eULL  \
}

#define RT_SMALL_POW_B1_INIT { \
    0x0000000000000001ULL, 0x000000004e67c6a7ULL, 0x1803671f3888c0f1ULL, 0x0cc3d4e6f03d6e99ULL, \
    0x1087e0e078733855ULL, 0x1f94e11d696f4d90ULL, 0x0930ef263fea48eaULL, 0x17c0b0dd9ee5a223ULL, \
    0x1713af43637b8d9eULL, 0x13d21fc3cc3e67e4ULL, 0x02a65975f65c928bULL, 0x133bec64a6262c9fULL, \
    0x0c0b891e7e838636ULL, 0x1d65028dd2d77f5bULL, 0x0a2bd91976b70031ULL, 0x07eed71e1629e36cULL, \
    0x1f0b47ea571cc9d0ULL, 0x0fcefb51f69eb302ULL, 0x1d85eb9b68841b41ULL, 0x1bf632ac68bf3a06ULL, \
    0x1414d01aac8c4776ULL, 0x0dd68d11f475bce2ULL, 0x12c724b585badbc7ULL, 0x1a1514fdfff497dbULL, \
    0x082ba75739076aceULL, 0x1f5fd488c158e781ULL, 0x03d44c0fa3d3206dULL, 0x1086f4bc750b599bULL, \
    0x0ccff6559190e3a5ULL, 0x02f79710025d93feULL, 0x16836403e1f91e42ULL, 0x1b7b11c296a10f83ULL, \
    0x0c34c3f8401a8a79ULL, 0x0267b9650b011e39ULL, 0x0c0fdc1597ee6de0ULL, 0x038c0c011832b382ULL, \
    0x0b74dc85dde883dcULL, 0x1f4485afca402d4eULL, 0x1e7319badde64e67ULL, 0x0cc7c41419ed1d6aULL, \
    0x1bf522878f648c6cULL, 0x07d9b393fb275134ULL, 0x16f8a158d69c4c1aULL, 0x051def03a5904920ULL, \
    0x044d50c3d2180296ULL, 0x03b3fcaf688e1c48ULL, 0x1c47df16789edd35ULL, 0x0438d844fa573240ULL, \
    0x0061b90381d78816ULL, 0x16d150e4dca43a3cULL, 0x0e6b97c4e23899b4ULL, 0x0cb68c022c8e8231ULL, \
    0x19d25ce2b88603baULL, 0x1f8305ac7168ca25ULL, 0x17cba1f5efcd0b50ULL, 0x1e1ed3da2cffc720ULL, \
    0x1474fbb6568a7879ULL, 0x07ba3d4d1650aa04ULL, 0x1cb82acda4a90575ULL, 0x0e27b92c42ec18bbULL, \
    0x1254e42953107f14ULL, 0x01c83f8f5802bd3cULL, 0x0a479356f7a7bcaeULL, 0x18192141518c76d8ULL, \
    0x103dd268b27ffe73ULL \
}

#define RT_ZERO_H1_INIT { \
    0x0000000000000000ULL, 0x0000000000000001ULL, 0x000000004e67c6a8ULL, 0x1803671f86f08799ULL, \
    0x04c73c06772df633ULL, 0x154f1ce6efa12e88ULL, 0x14e3fe0459107c19ULL, 0x1e14ed2a98fac503ULL, \
    0x15d59e0837e06727ULL, 0x0ce94d4b9b5bf4c6ULL, 0x00bb6d0f679a5cabULL, 0x0361c6855df6ef36ULL, \
    0x169db2ea041d1bd5ULL, 0x02a93c0882a0a20cULL, 0x000e3e9655782168ULL, 0x0a3a17afcc2f2199ULL, \
    0x1228eecde2590505ULL, 0x113436b83975ced6ULL, 0x0103320a301481d9ULL, 0x1e891da598989d1aULL, \
    0x1a7f50520157d721ULL, 0x0e94206cade41e98ULL, 0x1c6aad7ea259db7aULL, 0x0f31d2342814b742ULL, \
    0x0946e73228094f1eULL, 0x11728e896110b9ecULL, 0x10d263122269a16eULL, 0x14a6af21c63cc1dbULL, \
    0x052da3de3b481b77ULL, 0x11fd9a33ccd8ff1cULL, 0x14f53143cf36931aULL, 0x0b789547b12fb15dULL, \
    0x06f3a70a47d0c0e1ULL, 0x13286b0287eb4b5aULL, 0x1590246792ec6993ULL, 0x01a0007d2adad774ULL, \
    0x052c0c7e430d8af6ULL, 0x10a0e90420f60ed2ULL, 0x0fe56eb3eb363c21ULL, 0x0e58886ec91c8a89ULL, \
    0x1b204c82e309a7f3ULL, 0x17156f0a726e3460ULL, 0x1eef229e6d958594ULL, 0x15e7c3f74431d1afULL, \
    0x1b05b2fae9c21acfULL, 0x1f5303bebbda1d65ULL, 0x0307006e246839aeULL, 0x1f4edf849d0716e3ULL, \
    0x0387b7c9975e4924ULL, 0x03e970cd1935d13aULL, 0x1abac1b1f5da0b76ULL, 0x09265976d812a52bULL, \
    0x15dce57904a1275cULL, 0x0faf425bbd272b17ULL, 0x0f3248082e8ff53dULL, 0x06fde9fe1e5d008eULL, \
    0x051cbdd84b5cc7afULL, 0x1991b98ea1e74028ULL, 0x014bf6dbb837ea2dULL, 0x1e0421a95ce0efa2ULL, \
    0x0c2bdad59fcd085eULL, 0x1e80befef2dd8772ULL, 0x0048fe8e4ae044afULL, 0x0a9091e54288015dULL, \
    0x02a9b32694147836ULL \
}

#define RT_ZERO_POW2_H1_INIT { \
    0x0000000000000001ULL, 0x000000004e67c6a8ULL, 0x04c73c06772df633ULL, 0x15d59e0837e06727ULL, \
    0x1228eecde2590505ULL, 0x06f3a70a47d0c0e1ULL, 0x02a9b32694147836ULL, 0x00e446a7c0f893f2ULL, \
    0x0d9b423296c0867eULL, 0x013c5b7eee031010ULL, 0x052d6ca4456683fdULL, 0x023dbc65e5230d4cULL, \
    0x05624320807aa66fULL, 0x05ad6180ece7c8f2ULL, 0x0fedfaee1a73fed4ULL, 0x0a202ee57bfe9b21ULL, \
    0x10d834fb4a2e2bd6ULL, 0x0844e3f5fa16c2a8ULL, 0x1330bb0a89fb682cULL, 0x090a312fb5ea3a5fULL, \
    0x13400505f6f52712ULL, 0x0ea371cecba0e731ULL, 0x14b4facebf07abd0ULL, 0x020f2ad308b82430ULL, \
    0x0db710a02567327dULL, 0x14e7cb198fd92fc4ULL, 0x132164ebcd075486ULL, 0x0c6dd45bb9965254ULL, \
    0x1c777d04ce339c38ULL, 0x17b063c4374fc220ULL, 0x09c08b1835bc2e1fULL, 0x1f947c4ea8845b36ULL, \
    0x1b0ae3e72a31a7a7ULL, 0x0750dd3a8e6f739eULL, 0x01e4ba3a81b0747bULL, 0x0b71f73c39323a0cULL, \
    0x114a18d103c31b30ULL, 0x14b779e733506bdcULL, 0x0246ea8bd7e0c654ULL, 0x128e86e1daab48f9ULL, \
    0x1e169dd3e189786eULL, 0x055690d771ee933fULL, 0x07fecdb1fd943a53ULL, 0x000fdf994cad197fULL, \
    0x01f756549f68f64cULL, 0x1f70132c1cc635a0ULL, 0x1aa144f605a053e1ULL, 0x0d81c914928846bcULL, \
    0x094c19152d87f637ULL, 0x19598cd6d1e891cbULL, 0x0b5745e2254600c8ULL, 0x1e0f9af1d495dd88ULL, \
    0x02ac7d60467abd97ULL, 0x180e2a1d9f2adda8ULL, 0x0221ae7db0b4ea87ULL, 0x1eef8466bca7b0aaULL, \
    0x19db14f788d164f7ULL, 0x04269d55c0614a35ULL, 0x1b4594b0b0de979dULL, 0x0f130be87e5a8f0cULL, \
    0x01ad995117b593c3ULL, 0x000000004e67c6a8ULL, 0x04c73c06772df633ULL, 0x15d59e0837e06727ULL  \
}

#ifdef __CUDACC__
__device__ __constant__ uint64_t C_RT_POW_B1[64]       = RT_POW_B1_INIT;
__device__ __constant__ uint64_t C_RT_SMALL_POW_B1[65] = RT_SMALL_POW_B1_INIT;
__device__ __constant__ uint64_t C_RT_ZERO_H1[65]      = RT_ZERO_H1_INIT;
__device__ __constant__ uint64_t C_RT_ZERO_POW2_H1[64] = RT_ZERO_POW2_H1_INIT;
#endif

static constexpr uint64_t H_RT_POW_B1[64]       = RT_POW_B1_INIT;
static constexpr uint64_t H_RT_SMALL_POW_B1[65] = RT_SMALL_POW_B1_INIT;
static constexpr uint64_t H_RT_ZERO_H1[65]      = RT_ZERO_H1_INIT;
static constexpr uint64_t H_RT_ZERO_POW2_H1[64] = RT_ZERO_POW2_H1_INIT;

__host__ __device__ __forceinline__ void rt_run_geom_and_pow_p1(
    uint64_t cnt, uint64_t& out_g, uint64_t& out_p
) {
    if (cnt <= 64ULL) {
        uint32_t i = static_cast<uint32_t>(cnt);
#ifdef __CUDA_ARCH__
        out_g = C_RT_ZERO_H1[i];
        out_p = C_RT_SMALL_POW_B1[i];
#else
        out_g = H_RT_ZERO_H1[i];
        out_p = H_RT_SMALL_POW_B1[i];
#endif
        return;
    }
    uint64_t g = 0ULL;
    uint64_t p = 1ULL;
    uint64_t w = cnt;
    while (w != 0ULL) {
        uint32_t bi = ctz64_portable(w);
#ifdef __CUDA_ARCH__
        uint64_t pb = C_RT_POW_B1[bi];
        uint64_t zb = C_RT_ZERO_POW2_H1[bi];
#else
        uint64_t pb = H_RT_POW_B1[bi];
        uint64_t zb = H_RT_ZERO_POW2_H1[bi];
#endif
        g = add_mod_p1(mul_mod_p1(g, pb), zb);
        p = mul_mod_p1(p, pb);
        w &= (w - 1ULL);
    }
    out_g = g;
    out_p = p;
}

// =============================================================================
// Constants & Portable 118-Bit Unsigned Arithmetic (`RtU128`, ZERO `__uint128_t`)
// =============================================================================

static constexpr int32_t  RW_ID      = 0;
static constexpr int32_t  RW_X1      = 1;
static constexpr int32_t  RW_SHIFT1  = -1;
static constexpr int32_t  RW_UNKNOWN = (-2147483647 - 1);

static constexpr int64_t  RT_AFF_OVF_I64 = (-9223372036854775807LL - 1LL);
static constexpr int64_t  RT_AFF_LIMIT   = 1000000000000000000LL; // 10^18 (exact for RC2^40!)

static constexpr uint8_t  RW_KIND_ID   = 0u;
static constexpr uint8_t  RW_KIND_ATOM = 1u;
static constexpr uint8_t  RW_KIND_POW1 = 2u;
static constexpr uint8_t  RW_KIND_CAT  = 3u;

// Zero-byte-overhead `RwAff` pre-filter flags packed into `RwNodeSlot::aff_flags` (keeps `RwNodeSlot == 16B`!)
// Bits 0..5 match `in4in_gpu_slab_rs v0.8.4` bit-for-bit; bits 6..7 add exact `first_cnt==1` `top_aff` pre-filter!
static constexpr uint8_t  RW_FLAG_TOP_POS_OK  = 1u << 0;
static constexpr uint8_t  RW_FLAG_TOP_NEG_OK  = 1u << 1;
static constexpr uint8_t  RW_FLAG_Z_POS_OK    = 1u << 2;
static constexpr uint8_t  RW_FLAG_Z_NEG_OK    = 1u << 3;
static constexpr uint8_t  RW_FLAG_Z_POS_AT1   = 1u << 4;
static constexpr uint8_t  RW_FLAG_Z_NEG_AT1   = 1u << 5;
static constexpr uint8_t  RW_FLAG_TOP_POS_AT1 = 1u << 6;
static constexpr uint8_t  RW_FLAG_TOP_NEG_AT1 = 1u << 7;

static constexpr uint32_t DAG_SYM_INF        = 0xFFFFFFFFu;
static constexpr uint32_t DAG_RID_EMPTY      = 0u;
static constexpr uint32_t DAG_RID_ZERO       = 1u; // RUN(0, 1) = [0]

static constexpr uint8_t  DAG_ROPE_EMPTY     = 0u;
static constexpr uint8_t  DAG_ROPE_RUN       = 1u;
static constexpr uint8_t  DAG_ROPE_CAT       = 2u;

static constexpr uint64_t DAG_Z_LUT_MAX      = 128ULL;
static constexpr uint32_t DAG_ROPE_BASE_LEN  = static_cast<uint32_t>(DAG_Z_LUT_MAX) + 1u;
static constexpr uint32_t DAG_SYM_LUT_LEN    = 128u;

static constexpr uint32_t DAG_HASH_MAX_PROBE  = 16u;
static constexpr uint8_t  DAG_MAX_ROPE_HEIGHT = 220u;
static constexpr uint64_t DAG_LEN_HI_MASK     = (1ULL << 54) - 1ULL;
static constexpr uint32_t DAG_MAX_CHAIN_LEN   = 64u;
static constexpr uint32_t RT_MAX_SOFT_CLEARS  = 2u;
static constexpr uint8_t  DAG_LJUMP_MIN_HEIGHT = 12u;
static constexpr uint8_t  RT_HYBRID_MIN_H      = 12u;
static constexpr uint32_t DAG_LJUMP_MAX_LEVELS = 5u;    // 2^1=2 .. 2^5=32 left-spine hops per 32B cache slot!
static constexpr uint32_t DAG_LJUMP_CACHE_CAP  = 8192u; // 8192 * 32B = 256 KiB L2-hot, O(1) epoch flush!

static constexpr uint64_t GC_DEFAULT_BUDGET   = 65536ULL;
static constexpr uint32_t GC_MAX_BUDGET_FAILS = 3u;

static constexpr uint32_t RT_EVAL_STK_CAP = 16384u;
static constexpr uint32_t RT_EQ_STK_CAP   = 4096u;
static constexpr uint32_t RT_CMP_STK_CAP  = 4096u;
static constexpr uint32_t RT_K1_STK_CAP   = 4096u;
static constexpr uint32_t RT_SPINE_CAP    = 256u;

static constexpr int8_t GC_ORD_LESS    = -1;
static constexpr int8_t GC_ORD_EQUAL   = 0;
static constexpr int8_t GC_ORD_GREATER = 1;
static constexpr int8_t GC_ORD_UNKNOWN = 127;

static constexpr int32_t RT_ERR_OK        = 0;
static constexpr int32_t RT_ERR_OVERFLOW  = 1;
static constexpr int32_t RT_ERR_BUDGET    = 2;
static constexpr int32_t RT_ERR_POOL_FULL = 3;

struct __align__(16) RtU128 {
    uint64_t lo;
    uint64_t hi;

    __host__ __device__ __forceinline__ static RtU128 zero() { return RtU128{0ULL, 0ULL}; }
    __host__ __device__ __forceinline__ static RtU128 from_u64(uint64_t v) { return RtU128{v, 0ULL}; }
    __host__ __device__ __forceinline__ bool is_zero() const { return (lo | hi) == 0ULL; }
    __host__ __device__ __forceinline__ bool fits_u64() const { return hi == 0ULL; }
    __host__ __device__ __forceinline__ bool operator==(const RtU128& o) const { return lo == o.lo && hi == o.hi; }
    __host__ __device__ __forceinline__ bool operator!=(const RtU128& o) const { return lo != o.lo || hi != o.hi; }
    __host__ __device__ __forceinline__ bool operator<(const RtU128& o) const {
        return (hi != o.hi) ? (hi < o.hi) : (lo < o.lo);
    }
    __host__ __device__ __forceinline__ bool operator<=(const RtU128& o) const {
        return (hi != o.hi) ? (hi < o.hi) : (lo <= o.lo);
    }
    __host__ __device__ __forceinline__ bool operator>(const RtU128& o) const {
        return (hi != o.hi) ? (hi > o.hi) : (lo > o.lo);
    }
    __host__ __device__ __forceinline__ bool operator>=(const RtU128& o) const {
        return (hi != o.hi) ? (hi > o.hi) : (lo >= o.lo);
    }
    __host__ __device__ __forceinline__ static int8_t cmp(const RtU128& a, const RtU128& b) {
        if (a.hi != b.hi) return (a.hi < b.hi) ? GC_ORD_LESS : GC_ORD_GREATER;
        if (a.lo != b.lo) return (a.lo < b.lo) ? GC_ORD_LESS : GC_ORD_GREATER;
        return GC_ORD_EQUAL;
    }
    __host__ __device__ __forceinline__ static RtU128 add(const RtU128& a, const RtU128& b) {
        uint64_t s_lo = a.lo + b.lo;
        uint64_t c = (s_lo < a.lo) ? 1ULL : 0ULL;
        return RtU128{s_lo, a.hi + b.hi + c};
    }
    __host__ __device__ __forceinline__ static bool add_checked_118(const RtU128& a, const RtU128& b, RtU128& out) {
        uint64_t s_lo = a.lo + b.lo;
        uint64_t c = (s_lo < a.lo) ? 1ULL : 0ULL;
        uint64_t s_hi = a.hi + b.hi + c;
        if (s_hi < a.hi || s_hi > DAG_LEN_HI_MASK) return false;
        out = RtU128{s_lo, s_hi};
        return true;
    }
    __host__ __device__ __forceinline__ static RtU128 sub(const RtU128& a, const RtU128& b) {
        uint64_t d_lo = a.lo - b.lo;
        uint64_t br = (a.lo < b.lo) ? 1ULL : 0ULL;
        return RtU128{d_lo, a.hi - b.hi - br};
    }
};
static_assert(sizeof(RtU128) == 16, "RtU128 must be 16B");

// Exact signed/unsigned safe helpers (ZERO i128, ZERO UB!)
__host__ __device__ __forceinline__ int32_t rw_inv(int32_t w) {
    return (w == RW_UNKNOWN) ? RW_UNKNOWN : -w;
}

__host__ __device__ __forceinline__ uint32_t rw_abs_u32(int32_t w) {
    return (w < 0) ? static_cast<uint32_t>(-static_cast<int64_t>(w)) : static_cast<uint32_t>(w);
}

__host__ __device__ __forceinline__ bool gc_chk_add_u64(uint64_t a, uint64_t b, uint64_t& out) {
    uint64_t s = a + b;
    if (s < a) return false;
    out = s;
    return true;
}

__host__ __device__ __forceinline__ bool gc_chk_add_i64(int64_t a, int64_t b, int64_t& out) {
    if ((b > 0LL && a > (9223372036854775807LL - b)) ||
        (b < 0LL && a < ((-9223372036854775807LL - 1LL) - b))) {
        return false;
    }
    out = a + b;
    return true;
}

// Exact check: (base as i128) + (p as i128) >= 1
__host__ __device__ __forceinline__ bool rt_u64_add_i64_ge1(uint64_t base, int64_t p) {
    if (p >= 0LL) return (base >= 1ULL) || (p >= 1LL);
    uint64_t ap = static_cast<uint64_t>(-(p + 1LL)) + 1ULL;
    return base > ap;
}

// Exact checked computation of out = (base as i128) + (delta as i128) in [1, UINT64_MAX]
__host__ __device__ __forceinline__ bool rt_u64_add_i64_pos(uint64_t base, int64_t delta, uint64_t& out) {
    if (delta >= 0LL) {
        uint64_t d = static_cast<uint64_t>(delta);
        uint64_t s = base + d;
        if (s < base || s == 0ULL) return false;
        out = s;
        return true;
    } else {
        uint64_t ad = static_cast<uint64_t>(-(delta + 1LL)) + 1ULL;
        if (base <= ad) return false;
        out = base - ad;
        return true;
    }
}

__host__ __device__ __forceinline__ int8_t gc_cmp_u32(uint32_t a, uint32_t b) {
    return (a < b) ? GC_ORD_LESS : ((a > b) ? GC_ORD_GREATER : GC_ORD_EQUAL);
}

// =============================================================================
// Power-of-2 Fixed-Slab POD Structs (`static_assert` Enforced!)
// =============================================================================

struct __align__(16) RwNodeSlot {
    uint8_t  kind;
    uint8_t  aff_flags; // Zero-load affine pre-filter flags packed into existing padding byte (still 16B!)
    uint16_t w_len;
    uint32_t max_idx;
    uint64_t uv_or_exp;

    __host__ __device__ __forceinline__ static uint64_t pack_cat(int32_t u, int32_t v) {
        return static_cast<uint64_t>(static_cast<uint32_t>(u)) |
               (static_cast<uint64_t>(static_cast<uint32_t>(v)) << 32);
    }
    __host__ __device__ __forceinline__ uint32_t atom_e() const { return static_cast<uint32_t>(uv_or_exp); }
    __host__ __device__ __forceinline__ uint64_t exp() const { return uv_or_exp; }
    __host__ __device__ __forceinline__ int32_t  u() const { return static_cast<int32_t>(static_cast<uint32_t>(uv_or_exp)); }
    __host__ __device__ __forceinline__ int32_t  v() const { return static_cast<int32_t>(static_cast<uint32_t>(uv_or_exp >> 32)); }

    __host__ __device__ __forceinline__ bool as_pow1_signed(bool neg, int64_t& out) const {
        int64_t k = 0;
        if (kind == RW_KIND_ATOM && atom_e() == 1u) {
            k = 1LL;
        } else if (kind == RW_KIND_POW1) {
            if (uv_or_exp <= 9223372036854775807ULL) {
                k = static_cast<int64_t>(uv_or_exp);
            } else {
                return false;
            }
        } else {
            return false;
        }
        out = neg ? -k : k;
        return true;
    }
};

// Upgraded 32-byte 64-bit `48C`/`51F` invertible affine shift metadata (`+/-10^{18}`, exact for `RC2^40`!)
struct __align__(16) RwAffSlot {
    int64_t top_delta;
    int64_t top_min;
    int64_t z_delta;
    int64_t z_min;

    __host__ __device__ __forceinline__ static void aff_comp(
        int64_t du, int64_t pu, int64_t dv, int64_t pv, int64_t& out_d, int64_t& out_p
    ) {
        if (pu == RT_AFF_OVF_I64 || pv == RT_AFF_OVF_I64) {
            out_d = RT_AFF_OVF_I64; out_p = RT_AFF_OVF_I64; return;
        }
        // Invariant: |du|, |pu|, |dv|, |pv| <= 10^18 => sum <= 2*10^18 < INT64_MAX (zero overflow!)
        int64_t d  = du + dv;
        int64_t p2 = du + pv;
        int64_t p  = (pu <= p2) ? pu : p2;
        if (d >= -RT_AFF_LIMIT && d <= RT_AFF_LIMIT && p >= -RT_AFF_LIMIT && p <= RT_AFF_LIMIT) {
            out_d = d;
            out_p = p;
        } else {
            out_d = RT_AFF_OVF_I64; out_p = RT_AFF_OVF_I64;
        }
    }

    __host__ __device__ __forceinline__ static void aff_inv(
        int64_t d, int64_t p, int64_t& out_d, int64_t& out_p
    ) {
        if (p == RT_AFF_OVF_I64) {
            out_d = RT_AFF_OVF_I64; out_p = RT_AFF_OVF_I64; return;
        }
        int64_t id = -d;
        int64_t ip = p - d;
        if (id >= -RT_AFF_LIMIT && id <= RT_AFF_LIMIT && ip >= -RT_AFF_LIMIT && ip <= RT_AFF_LIMIT) {
            out_d = id;
            out_p = ip;
        } else {
            out_d = RT_AFF_OVF_I64; out_p = RT_AFF_OVF_I64;
        }
    }

    __host__ __device__ __forceinline__ uint8_t pack_flags() const {
        uint8_t f = 0u;
        if (top_min != RT_AFF_OVF_I64) {
            f |= RW_FLAG_TOP_POS_OK;
            if (top_min >= 0LL) f |= RW_FLAG_TOP_POS_AT1;
            int64_t id = 0LL, ip = 0LL;
            aff_inv(top_delta, top_min, id, ip);
            if (ip != RT_AFF_OVF_I64) {
                f |= RW_FLAG_TOP_NEG_OK;
                if (ip >= 0LL) f |= RW_FLAG_TOP_NEG_AT1;
            }
        }
        if (z_min != RT_AFF_OVF_I64) {
            f |= RW_FLAG_Z_POS_OK;
            if (z_min >= 0LL) f |= RW_FLAG_Z_POS_AT1;
            int64_t zd = 0LL, zp = 0LL;
            aff_inv(z_delta, z_min, zd, zp);
            if (zp != RT_AFF_OVF_I64) {
                f |= RW_FLAG_Z_NEG_OK;
                if (zp >= 0LL) f |= RW_FLAG_Z_NEG_AT1;
            }
        }
        return f;
    }

    __host__ __device__ __forceinline__ void top_aff_dir(bool neg, int64_t& d, int64_t& p) const {
        if (neg) aff_inv(top_delta, top_min, d, p);
        else { d = top_delta; p = top_min; }
    }

    __host__ __device__ __forceinline__ void z_aff_dir(bool neg, int64_t& d, int64_t& p) const {
        if (neg) aff_inv(z_delta, z_min, d, p);
        else { d = z_delta; p = z_min; }
    }
};

// 64-byte persistent AVL-balanced RLE-normal `DagRope` slot (118-bit exact length + 61-bit Mersenne hash!)
// Grouped into four 16-byte `uint4` hot chunks so `eval_at`/`rt_lookup`/`atomic_step` load only 16B-32B!
struct __align__(16) DagRopeSlot {
    uint64_t len_lo;    // @0   Chunk 0 (`DagRopeLenKH`): len(), height(), kind()
    uint64_t len_hi_kh; // @8   bits 0..53: len_hi; bits 54..61: height (u8); bits 62..63: kind (u8)
    uint64_t first_cnt; // @16  Chunk 1 (`DagRopeHead`):  first_cnt, first_sym, a (1x LDG.E.128!)
    uint32_t first_sym; // @24  INF if EMPTY
    uint32_t a;         // @28  RUN: sym; CAT: left_rid
    uint64_t last_cnt;  // @32  Chunk 2 (`DagRopeEnd`):   last_cnt, last_sym, b
    uint32_t last_sym;  // @40  INF if EMPTY
    uint32_t b;         // @44  RUN: 0;   CAT: right_rid
    uint64_t h1;        // @48  Chunk 3 (`DagRopeHash`):  61-bit Mersenne rolling hash & power
    uint64_t p1;        // @56

    __host__ __device__ __forceinline__ static void pack_len_hi_kh(
        RtU128 ln, uint8_t height, uint8_t kind, uint64_t& out_lo, uint64_t& out_hi_kh
    ) {
        out_lo = ln.lo;
        out_hi_kh = (ln.hi & DAG_LEN_HI_MASK) |
                    (static_cast<uint64_t>(height) << 54) |
                    ((static_cast<uint64_t>(kind) & 3ULL) << 62);
    }
    __host__ __device__ __forceinline__ RtU128  len() const { return RtU128{len_lo, len_hi_kh & DAG_LEN_HI_MASK}; }
    __host__ __device__ __forceinline__ uint8_t height() const { return static_cast<uint8_t>((len_hi_kh >> 54) & 0xFFULL); }
    __host__ __device__ __forceinline__ uint8_t kind() const { return static_cast<uint8_t>(len_hi_kh >> 62); }
};

struct __align__(16) DagRopeLenKH {
    uint64_t len_lo;
    uint64_t len_hi_kh;
    __host__ __device__ __forceinline__ RtU128  len() const { return RtU128{len_lo, len_hi_kh & DAG_LEN_HI_MASK}; }
    __host__ __device__ __forceinline__ uint8_t height() const { return static_cast<uint8_t>((len_hi_kh >> 54) & 0xFFULL); }
    __host__ __device__ __forceinline__ uint8_t kind() const { return static_cast<uint8_t>(len_hi_kh >> 62); }
};

struct __align__(16) DagRopeHead {
    uint64_t first_cnt;
    uint32_t first_sym;
    uint32_t a;
};

struct __align__(16) DagRopeEnd {
    uint64_t last_cnt;
    uint32_t last_sym;
    uint32_t b;
};

struct __align__(16) DagRopeHash {
    uint64_t h1;
    uint64_t p1;
};

// 32-byte epoch-stamped Sprint 52C left-spine binary-lifting cache slot (`2^1..2^5` hops) for deep `DagRope`s!
struct __align__(16) DagJumpNode {
    uint32_t epoch;
    uint32_t rid;
    uint32_t levels; // 1..=5 valid entries in `tgt`
    uint32_t tgt[DAG_LJUMP_MAX_LEVELS];
};

static constexpr uint32_t RT_EPOCH12_MASK  = 0x0FFFu;
static constexpr uint32_t RT_HEAD_EMPTY20  = 0x000FFFFFu;

// 8-byte (single 64-bit `LDG.E.64` load!) epoch-stamped direct head pointer + 32-bit exact
// symbol-set zero-load pre-filter per signed `RankWordId` (-50% `rt_heads` VRAM & 2x L2 density!).
// Layout of `raw: uint64_t`:
//   bits  0..12: epoch (1..4095; 0 = empty/invalid)
//   bits 12..32: head20 (0..1,048,574; RT_HEAD_EMPTY20 = 0xFFFFF = empty)
//   bits 32..64: sym_mask32 (exact bit for symbols 0..30, bit 31 for >= 31; zero-shift R_hi!)
struct __align__(8) RtHeadSlot {
    uint64_t raw;

    __host__ __device__ __forceinline__ static RtHeadSlot pack(
        uint32_t epoch12, uint32_t head20, uint32_t sym_mask32
    ) {
        return RtHeadSlot{
            static_cast<uint64_t>(epoch12 & RT_EPOCH12_MASK) |
            (static_cast<uint64_t>(head20 & RT_HEAD_EMPTY20) << 12) |
            (static_cast<uint64_t>(sym_mask32) << 32)
        };
    }
    __host__ __device__ __forceinline__ uint32_t epoch() const {
        return static_cast<uint32_t>(raw) & RT_EPOCH12_MASK;
    }
    __host__ __device__ __forceinline__ uint32_t head() const {
        return static_cast<uint32_t>(raw) >> 12;
    }
    __host__ __device__ __forceinline__ uint32_t sym_mask() const {
        return static_cast<uint32_t>(raw >> 32);
    }
    __host__ __device__ __forceinline__ void or_sym_mask(uint32_t rec_mask) {
        raw |= (static_cast<uint64_t>(rec_mask) << 32);
    }
};

// Power-of-2 32-byte `RangeTable_DAG` record `(p, [lo, hi], q)` with 0-byte-growth inline fast-reject metadata!
struct __align__(16) RtRecSlot {
    uint32_t p;
    uint32_t q;
    uint32_t lo;
    uint32_t hi;
    uint32_t next;
    uint32_t p_first;
    uint32_t p_len32;   // exact len.lo if len.hi==0 && len.lo < 0xFFFFFFFFu, else 0xFFFFFFFFu
    uint32_t p_fc_kind; // bit 31: (kind == DAG_ROPE_RUN), bits 0..30: min(first_cnt, 0x7FFFFFFFu)
};

struct RtRecVal {
    uint32_t p;
    uint32_t q;
    uint32_t lo;
    uint32_t hi;

    __host__ __device__ __forceinline__ static RtRecVal id_all() {
        return RtRecVal{DAG_RID_EMPTY, DAG_RID_EMPTY, 0u, DAG_SYM_INF};
    }
};

struct __align__(16) DagEqMemoSlot {
    uint32_t epoch;
    uint32_t u;
    uint32_t v;
    uint32_t _pad;
    RtU128   ou;
    RtU128   ov;
    RtU128   len;
};

struct __align__(16) ZeroEvalSlot {
    uint32_t epoch;
    int32_t  w;
    uint32_t out_rid;
    uint32_t _pad;
};

struct __align__(8) GcEpochSlot {
    uint64_t raw; // bits 0..15 = epoch, 16..31 = fp16, 32..63 = val

    __host__ __device__ __forceinline__ static uint64_t pack(uint16_t ep, uint16_t fp, uint32_t val) {
        return static_cast<uint64_t>(ep) |
               (static_cast<uint64_t>(fp) << 16) |
               (static_cast<uint64_t>(val) << 32);
    }
    __host__ __device__ __forceinline__ static uint16_t unpack_ep(uint64_t r) { return static_cast<uint16_t>(r & 0xFFFFULL); }
    __host__ __device__ __forceinline__ static uint16_t unpack_fp(uint64_t r) { return static_cast<uint16_t>((r >> 16) & 0xFFFFULL); }
    __host__ __device__ __forceinline__ static uint32_t unpack_val(uint64_t r) { return static_cast<uint32_t>(r >> 32); }
};

struct __align__(16) GcK1MemoSlot {
    uint32_t epoch;
    int32_t  w;
    uint32_t in_c;
    uint32_t in_h;
    uint32_t out_c;
    uint32_t out_h;
    uint64_t _pad;
};

struct __align__(16) GcWordOrdSlot {
    uint32_t epoch;
    uint32_t node_id;
    int32_t  ord;
    uint32_t _pad;
};

struct __align__(8) L0RwSlot {
    int32_t rw[2];
};

struct __align__(16) L0BkRwSlot {
    int32_t rw[8];
};

// Compile-Time Power-of-2 Fixed-Slab POD Width Assertions!
static_assert(sizeof(RwNodeSlot)    == 16, "RwNodeSlot must be 16B");
static_assert(sizeof(RwAffSlot)     == 32, "RwAffSlot must be 32B");
static_assert(sizeof(DagRopeSlot)   == 64, "DagRopeSlot must be 64B");
static_assert(sizeof(DagJumpNode)   == 32, "DagJumpNode must be 32B");
static_assert(sizeof(RtHeadSlot)    ==  8, "RtHeadSlot must be 8B");
static_assert(sizeof(RtRecSlot)     == 32, "RtRecSlot must be 32B");
static_assert(sizeof(DagEqMemoSlot) == 64, "DagEqMemoSlot must be 64B");
static_assert(sizeof(ZeroEvalSlot)  == 16, "ZeroEvalSlot must be 16B");
static_assert(sizeof(GcEpochSlot)   ==  8, "GcEpochSlot must be 8B");
static_assert(sizeof(GcK1MemoSlot)  == 32, "GcK1MemoSlot must be 32B");
static_assert(sizeof(GcWordOrdSlot) == 16, "GcWordOrdSlot must be 16B");
static_assert(sizeof(L0RwSlot)      ==  8, "L0RwSlot must be 8B");
static_assert(sizeof(L0BkRwSlot)    == 32, "L0BkRwSlot must be 32B");

// =============================================================================
// Stackless Iterative Frame Structs (Preallocated in VRAM Scratch!)
// =============================================================================

static constexpr uint8_t RTF_EVAL             = 0u;
static constexpr uint8_t RTF_EVAL_ZERO        = 1u;
static constexpr uint8_t RTF_SECOND           = 2u;
static constexpr uint8_t RTF_SECOND_FROM_ZERO = 3u;
static constexpr uint8_t RTF_MERGE            = 4u;
static constexpr uint8_t RTF_STORE_ZERO       = 5u;

struct __align__(16) RtEvalFrame {
    uint8_t  kind;
    uint8_t  _pad0[3];
    int32_t  w;
    uint32_t p_or_x;
    uint32_t q;
    uint32_t lo;
    uint32_t hi;
    uint32_t _pad1[2];
};

static constexpr uint8_t RTSF_CHECK   = 0u;
static constexpr uint8_t RTSF_MARK_EQ = 1u;

struct __align__(16) RtSliceFrame {
    uint8_t  kind;
    uint8_t  _pad0[3];
    uint32_t u;
    uint32_t v;
    uint32_t _pad1;
    RtU128   ou;
    RtU128   ov;
    RtU128   len;
};

struct __align__(8) RtJoinFrame {
    uint8_t  side; // 0 = left sibling saved, 1 = right sibling saved
    uint8_t  _pad[3];
    uint32_t sibling;
};

static constexpr uint8_t K1FRAME_EVAL   = 0u;
static constexpr uint8_t K1FRAME_SECOND = 1u;
static constexpr uint8_t K1FRAME_STORE  = 2u;

struct __align__(16) K1EvalFrame {
    uint8_t  kind;
    uint8_t  _pad[3];
    int32_t  w;
    uint32_t c;
    uint32_t h;
};

static_assert(sizeof(RtEvalFrame)  == 32, "RtEvalFrame must be 32B");
static_assert(sizeof(RtSliceFrame) == 64, "RtSliceFrame must be 64B");
static_assert(sizeof(RtJoinFrame)  ==  8, "RtJoinFrame must be 8B");
static_assert(sizeof(K1EvalFrame)  == 16, "K1EvalFrame must be 16B");

static constexpr uint32_t RT_FAST_EVAL_CAP = 256u;

// 14 KiB On-Chip `__shared__` Hot-Stack Overlay (SM 8.9 20-cycle SRAM, zero L2 traffic!)
struct RtFastStacks {
    RtEvalFrame eval_stk[RT_FAST_EVAL_CAP];
    RtJoinFrame join_stk[RT_SPINE_CAP];
    uint32_t    spine_buf[RT_SPINE_CAP];
    uint32_t    drop_stk[RT_SPINE_CAP];
    uint32_t    drop_pref_stk[RT_SPINE_CAP];
    uint32_t    shift_spine[RT_SPINE_CAP];
};

struct RtDagScratch {
    RtEvalFrame  eval_stk[RT_EVAL_STK_CAP];
    RtSliceFrame eq_stk[RT_EQ_STK_CAP];
    RtSliceFrame cmp_stk[RT_CMP_STK_CAP];
    K1EvalFrame  k1_stk[RT_K1_STK_CAP];
    RtJoinFrame  join_stk[RT_SPINE_CAP];
    uint32_t     drop_stk[RT_SPINE_CAP];
    uint32_t     drop_pref_stk[RT_SPINE_CAP];
    uint32_t     spine_buf[RT_SPINE_CAP];
    uint32_t     shift_spine[RT_SPINE_CAP];
};

struct RtDagCtrl {
    uint32_t dag_lock;
    uint32_t rt_lock;

    uint32_t dag_len;
    uint32_t dag_cap;
    uint32_t dag_mask;

    uint32_t rope_len;
    uint32_t rope_cap;
    uint32_t rope_mask;
    uint32_t ljump_mask;
    uint32_t ljump_len;
    uint32_t last_run_x;     // 20-cycle __shared__ cache of deep `x -> x[x.first_cnt]`
    uint32_t last_run_nxt;
    uint32_t has_canon_unions;
    uint32_t canon_dirty_max;
    uint32_t has_zero_memo;
    uint32_t diag_rt_active_gates;
    uint32_t diag_rt_peak_active_gates;
    uint32_t diag_rt_max_gate_misses;

    uint32_t rt_heads_cap;
    uint32_t rt_rec_len;
    uint32_t rt_rec_cap;

    uint32_t zero_eval_mask;
    uint32_t eq_memo_mask;
    uint32_t k1_memo_mask;
    uint32_t word_ord_mask;

    uint16_t dag_epoch;
    uint16_t intern_epoch;
    uint32_t rt_epoch;       // governs `zero_eval_memo` & `eq_memo`
    uint32_t rt_table_epoch; // governs `rt_heads` ONLY (independent O(1) flush!)
    uint32_t memo_epoch;     // governs `k1_memo` & `word_ord_cache`

    uint32_t max_sym_used;
    uint32_t rw_active;
    uint32_t rw_tainted;
    uint32_t dag_overflowed;
    uint32_t saturated;
    uint32_t rt_dag_enabled;
    uint32_t budget_fails;
    uint32_t soft_clears;

    uint64_t total_ops;
    uint64_t max_total_ops;

    // L1-resident direct LUTs (0 hash probes for small symbols!)
    uint32_t run1_lut[DAG_SYM_LUT_LEN];
    uint32_t pair_0e_lut[DAG_SYM_LUT_LEN];
    uint32_t pair_e0_lut[DAG_SYM_LUT_LEN];

    // Telemetry counters
    uint64_t diag_rt_hits;
    uint64_t diag_rt_misses;
    uint64_t diag_rt_inserts;
    uint64_t diag_rt_merges;
    uint64_t diag_rt_subsumed;
    uint64_t diag_rt_chain_capped;
    uint64_t diag_rt_merge_misses;
    uint64_t diag_rt_zero_misses;
    uint64_t diag_rt_root_calls;
    uint64_t diag_rt_eval_calls;
    uint64_t diag_rt_fast_rejects;
    uint64_t diag_rt_zero_hits;
    uint64_t diag_lift_peels;
    uint64_t diag_dag_ljumps;
    uint32_t diag_rt_max_w;
    uint32_t diag_rt_max_h;
    uint64_t diag_aff_top_hits;
    uint64_t diag_aff_z_hits;
    uint64_t diag_invisible_skips;
    uint64_t diag_zero_memo_hits;
    uint64_t diag_soft_clears;
    uint64_t diag_table_flushes;
    uint64_t diag_budget_hits;
    uint64_t diag_pool_ovf;
    uint64_t diag_stk_ovf;
    uint64_t diag_trunc_ambig;
    uint64_t diag_unknown_rw;
    uint64_t diag_rope_hits;
    uint64_t audit_checked;
    uint64_t audit_mismatches;
    uint32_t v14_comb_jump_enabled;
    uint32_t _v14_pad;
    uint64_t diag_conj_pow_jumps;
    uint64_t diag_comb_orbit_jumps;
    uint64_t diag_comb_orbit_steps_skipped;
    uint64_t diag_comb_norm_hits;
    uint64_t diag_fixed_germ_jumps;
    uint64_t diag_fixed_germ_steps_skipped;
};

// =============================================================================
// Full Unified Device + Host `RtDagView` (`RankWordDAG` + `RangeTable_DAG`)
// =============================================================================

template <bool SL = false>
struct RtDagViewT {
    RwNodeSlot*    dag_nodes;
    RwAffSlot*     dag_affs;
    uint64_t*      dag_intern;      // GcEpochSlot raw words (lock-free CTA reads)
    DagRopeSlot*   ropes;
    uint32_t*      canon_parent;
    uint64_t*      rope_intern;
    DagJumpNode*   ljump_cache;
    RtHeadSlot*    rt_heads;
    RtRecSlot*     rt_recs;
    uint32_t*      rt_gate_misses;  // nullable epoch12|misses20 side array for exact 63B/63C W_online (+0B POD!)
    ZeroEvalSlot*  zero_eval_memo;
    DagEqMemoSlot* eq_memo;
    GcK1MemoSlot*  k1_memo;
    GcWordOrdSlot* word_ord_cache;
    RtDagCtrl*     ctrl;
    RtDagScratch*  scratch;
    RtFastStacks*  fast; // Optional SM 8.9 `__shared__` fast-stack overlay (`nullptr` on host)

    template <bool NewSL>
    __host__ __device__ __forceinline__ RtDagViewT<NewSL> to_mode() const {
        return RtDagViewT<NewSL>{
            dag_nodes, dag_affs, dag_intern, ropes, canon_parent, rope_intern,
            ljump_cache, rt_heads, rt_recs, rt_gate_misses, zero_eval_memo,
            eq_memo, k1_memo, word_ord_cache, ctrl, scratch, fast
        };
    }

    // -------------------------------------------------------------------------
    // Base Constant Initialization (call once on allocation; read-only forever!)
    // -------------------------------------------------------------------------
    __host__ __device__ static void init_static_base_tables(
        DagRopeSlot* ropes_p, uint32_t* canon_p
    ) {
        uint64_t elo = 0ULL, ehi = 0ULL;
        DagRopeSlot::pack_len_hi_kh(RtU128::zero(), 0u, DAG_ROPE_EMPTY, elo, ehi);
        ropes_p[DAG_RID_EMPTY] = DagRopeSlot{
            elo, ehi, 0ULL, DAG_SYM_INF, 0u, 0ULL, DAG_SYM_INF, 0u, 0ULL, 1ULL
        };
        canon_p[DAG_RID_EMPTY] = 0u;
        for (uint64_t c = 1ULL; c <= DAG_Z_LUT_MAX; ++c) {
            uint64_t g = 0ULL, p1 = 1ULL;
            rt_run_geom_and_pow_p1(c, g, p1);
            uint64_t lo = 0ULL, hi = 0ULL;
            DagRopeSlot::pack_len_hi_kh(RtU128::from_u64(c), 1u, DAG_ROPE_RUN, lo, hi);
            ropes_p[c] = DagRopeSlot{
                lo, hi, c, 0u, 0u, c, 0u, 0u, g, p1
            };
            canon_p[c] = 0u;
        }
    }

    __host__ __device__ static void init_dag_base_nodes(
        RwNodeSlot* nodes_p, RwAffSlot* affs_p
    ) {
        RwAffSlot aff0{0LL, 0LL, 0LL, 0LL};
        RwAffSlot aff1{1LL, 0LL, -1LL, -1LL};
        nodes_p[0] = RwNodeSlot{RW_KIND_ID,   aff0.pack_flags(), 0u, 0u, 0ULL};
        affs_p[0]  = aff0;
        nodes_p[1] = RwNodeSlot{RW_KIND_ATOM, aff1.pack_flags(), 1u, 1u, 1ULL};
        affs_p[1]  = aff1;
    }

    __host__ __device__ __forceinline__ static uint64_t hash_dag_node(uint8_t kind, uint64_t uv_or_exp) {
        return mix64((static_cast<uint64_t>(kind) << 56) ^ (uv_or_exp * 0x9e3779b97f4a7c15ULL));
    }

    __host__ __device__ __forceinline__ RwNodeSlot    ld_dag(uint32_t i) const { return gc_ld_ca_16(&dag_nodes[i]); }
    __host__ __device__ __forceinline__ RwAffSlot     ld_aff(uint32_t i) const { return gc_ld_ca_32(&dag_affs[i]); }
    __host__ __device__ __forceinline__ DagRopeSlot   ld_rope(uint32_t i) const { return gc_ld_ca_64(&ropes[i]); }
    __host__ __device__ __forceinline__ DagRopeLenKH  ld_rope_lkh(uint32_t i) const {
        return gc_ld_ca_16(reinterpret_cast<const DagRopeLenKH*>(&ropes[i].len_lo));
    }
    __host__ __device__ __forceinline__ DagRopeHead   ld_rope_head(uint32_t i) const {
        return gc_ld_ca_16(reinterpret_cast<const DagRopeHead*>(&ropes[i].first_cnt));
    }
    __host__ __device__ __forceinline__ DagRopeEnd    ld_rope_end(uint32_t i) const {
        return gc_ld_ca_16(reinterpret_cast<const DagRopeEnd*>(&ropes[i].last_cnt));
    }
    __host__ __device__ __forceinline__ DagRopeHash   ld_rope_hash(uint32_t i) const {
        return gc_ld_ca_16(reinterpret_cast<const DagRopeHash*>(&ropes[i].h1));
    }
    __host__ __device__ __forceinline__ uint32_t      ld_rope_a(uint32_t i) const { return gc_ld_ca_u32(&ropes[i].a); }
    __host__ __device__ __forceinline__ uint32_t      ld_rope_b(uint32_t i) const { return gc_ld_ca_u32(&ropes[i].b); }
    __host__ __device__ __forceinline__ uint32_t      ld_rope_first_sym(uint32_t i) const { return gc_ld_ca_u32(&ropes[i].first_sym); }
    __host__ __device__ __forceinline__ uint64_t      ld_rope_h1(uint32_t i) const { return gc_ld_ca_u64(&ropes[i].h1); }
    __host__ __device__ __forceinline__ RtHeadSlot    ld_rthead(uint32_t i) const { return RtHeadSlot{gc_ld_ca_u64(&rt_heads[i].raw)}; }
    __host__ __device__ __forceinline__ DagJumpNode   ld_ljump(uint32_t i) const { return gc_ld_ca_32(&ljump_cache[i]); }
    __host__ __device__ __forceinline__ RtRecSlot     ld_rtrec(uint32_t i) const { return gc_ld_ca_32(&rt_recs[i]); }
    __host__ __device__ __forceinline__ ZeroEvalSlot  ld_zmemo(uint32_t i) const { return gc_ld_ca_16(&zero_eval_memo[i]); }
    __host__ __device__ __forceinline__ DagEqMemoSlot ld_eq(uint32_t i) const { return gc_ld_ca_64(&eq_memo[i]); }
    __host__ __device__ __forceinline__ GcK1MemoSlot  ld_k1(uint32_t i) const { return gc_ld_ca_32(&k1_memo[i]); }

    __host__ __device__ __forceinline__ void st_eframe(uint32_t i, const RtEvalFrame& fr) const {
        if (fast != nullptr && i < RT_FAST_EVAL_CAP) fast->eval_stk[i] = fr;
        else scratch->eval_stk[i] = fr;
    }
    __host__ __device__ __forceinline__ RtEvalFrame ld_eframe(uint32_t i) const {
        if (fast != nullptr && i < RT_FAST_EVAL_CAP) return fast->eval_stk[i];
        return gc_ld_ca_32(&scratch->eval_stk[i]);
    }
    __host__ __device__ __forceinline__ void patch_merge_frame(uint32_t i, const RtRecVal& r) const {
        RtEvalFrame& mfr = (fast != nullptr && i < RT_FAST_EVAL_CAP) ? fast->eval_stk[i] : scratch->eval_stk[i];
        if (mfr.kind == RTF_MERGE) {
            mfr.p_or_x = r.p;
            mfr.q      = r.q;
            mfr.lo     = r.lo;
            mfr.hi     = r.hi;
        }
    }
    __host__ __device__ __forceinline__ void st_jframe(uint32_t i, RtJoinFrame fr) const {
        if (fast != nullptr) fast->join_stk[i] = fr;
        else scratch->join_stk[i] = fr;
    }
    __host__ __device__ __forceinline__ RtJoinFrame ld_jframe(uint32_t i) const {
        if (fast != nullptr) return fast->join_stk[i];
        return gc_ld_ca_8(&scratch->join_stk[i]);
    }
    __host__ __device__ __forceinline__ uint32_t* get_spine_buf() const { return (fast != nullptr) ? fast->spine_buf : scratch->spine_buf; }
    __host__ __device__ __forceinline__ uint32_t* get_drop_stk() const { return (fast != nullptr) ? fast->drop_stk : scratch->drop_stk; }
    __host__ __device__ __forceinline__ uint32_t* get_drop_pref_stk() const { return (fast != nullptr) ? fast->drop_pref_stk : scratch->drop_pref_stk; }
    __host__ __device__ __forceinline__ uint32_t* get_shift_spine() const { return (fast != nullptr) ? fast->shift_spine : scratch->shift_spine; }
    __host__ __device__ __forceinline__ uint32_t  ld_buf_u32(const uint32_t* p) const {
        return (fast != nullptr) ? *p : gc_ld_ca_u32(p);
    }
    __host__ __device__ __forceinline__ RtSliceFrame  ld_eqframe(uint32_t i) const { return gc_ld_ca_64(&scratch->eq_stk[i]); }
    __host__ __device__ __forceinline__ RtSliceFrame  ld_cmpframe(uint32_t i) const { return gc_ld_ca_64(&scratch->cmp_stk[i]); }
    __host__ __device__ __forceinline__ K1EvalFrame   ld_k1frame(uint32_t i) const { return gc_ld_ca_16(&scratch->k1_stk[i]); }

    // Re-seed `dag_intern` for nodes `1 .. dag_len` on GPU kernel entry (O(compiled_dag_len))
    __host__ __device__ void seed_dag_intern_prefix() const {
        if (ctrl == nullptr || dag_nodes == nullptr || dag_intern == nullptr) return;
        uint16_t ep = ctrl->dag_epoch;
        uint32_t mask = ctrl->dag_mask;
        uint32_t n = ctrl->dag_len;
        for (uint32_t idx = 1u; idx < n; ++idx) {
            RwNodeSlot nd = ld_dag(idx);
            uint64_t h = hash_dag_node(nd.kind, nd.uv_or_exp);
            uint16_t fp = static_cast<uint16_t>(h >> 48);
            uint32_t start = static_cast<uint32_t>(h) & mask;
            for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
                uint32_t bi = (start + step) & mask;
                if (GcEpochSlot::unpack_ep(dag_intern[bi]) != ep) {
                    dag_intern[bi] = GcEpochSlot::pack(ep, fp, idx);
                    break;
                }
            }
        }
        gc_fence_cta();
    }

    __host__ __device__ __forceinline__ bool is_rw_active() const {
        return (ctrl != nullptr) && (gc_ld_rlx_cta_u32(&ctrl->rw_active) != 0u);
    }

    __host__ __device__ __forceinline__ void taint_rw() const {
        if (ctrl == nullptr) return;
        if (gc_exch_cta_u32(&ctrl->rw_tainted, 1u) == 0u) {
            gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
        }
    }

    __host__ __device__ __forceinline__ void mark_saturated() const {
        if (ctrl == nullptr) return;
        gc_st_rel_cta_u32(&ctrl->saturated, 1u);
        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
    }

    // -------------------------------------------------------------------------
    // 1. Lock-Free Read / Warp-Safe Canonical Write `RankWordDAG` (`max_ts + 1`)
    //    with 64-Bit `RwAffSlot` (`+/-10^{18}`, exact for `RC2^40`!)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t dag_intern_or_alloc_leaf(
        uint8_t kind, uint16_t w_len, uint32_t max_idx, uint64_t uv_or_exp, RwAffSlot aff
    ) const {
        if (ctrl == nullptr || dag_nodes == nullptr) return RW_UNKNOWN;
        uint64_t h = hash_dag_node(kind, uv_or_exp);
        uint16_t ep = ctrl->dag_epoch;
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = ctrl->dag_mask;
        uint32_t start = static_cast<uint32_t>(h) & mask;

        if constexpr (SL) {
            uint32_t free_bi = NULL_IDX;
            for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
                uint32_t bi = (start + step) & mask;
                uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                if (GcEpochSlot::unpack_ep(raw) != ep) {
                    free_bi = bi;
                    break;
                }
                if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                uint32_t val = GcEpochSlot::unpack_val(raw);
                RwNodeSlot n = ld_dag(val);
                if (n.kind == kind && n.uv_or_exp == uv_or_exp) {
                    return static_cast<int32_t>(val);
                }
            }
            uint32_t len = ctrl->dag_len;
            if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                ctrl->dag_overflowed = 1u;
                ctrl->saturated = 1u;
                ctrl->rw_active = 0u;
                return RW_UNKNOWN;
            }
            dag_nodes[len] = RwNodeSlot{kind, aff.pack_flags(), w_len, max_idx, uv_or_exp};
            dag_affs[len]  = aff;
            ctrl->dag_len  = len + 1u;
            if (max_idx > ctrl->max_sym_used) ctrl->max_sym_used = max_idx;
            if (free_bi != NULL_IDX) {
                dag_intern[free_bi] = GcEpochSlot::pack(ep, fp, len);
            }
            return static_cast<int32_t>(len);
        } else {
        for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_acq_cta_u64(&dag_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) break;
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            RwNodeSlot n = ld_dag(val);
            if (n.kind == kind && n.uv_or_exp == uv_or_exp) {
                return static_cast<int32_t>(val);
            }
        }

        int32_t out_id = RW_UNKNOWN;
        bool done = false;
#ifdef __CUDA_ARCH__
        uint32_t ns = 32u;
#endif
        while (!done) {
            if (gc_ld_rlx_cta_u32(&ctrl->dag_lock) == 0u &&
                gc_cas_cta_u32(&ctrl->dag_lock, 0u, 1u) == 0u) {
                gc_fence_cta();
                uint32_t free_bi = NULL_IDX;
                int32_t found = 0;
                for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
                    uint32_t bi = (start + step) & mask;
                    uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                    if (GcEpochSlot::unpack_ep(raw) != ep) {
                        free_bi = bi;
                        break;
                    }
                    if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                    uint32_t val = GcEpochSlot::unpack_val(raw);
                    RwNodeSlot n = ld_dag(val);
                    if (n.kind == kind && n.uv_or_exp == uv_or_exp) {
                        found = static_cast<int32_t>(val);
                        break;
                    }
                }
                if (found != 0) {
                    out_id = found;
                } else {
                    uint32_t len = ctrl->dag_len;
                    if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                        ctrl->dag_overflowed = 1u;
                        ctrl->saturated = 1u;
                        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
                        out_id = RW_UNKNOWN;
                    } else {
                        dag_nodes[len] = RwNodeSlot{kind, aff.pack_flags(), w_len, max_idx, uv_or_exp};
                        dag_affs[len]  = aff;
                        ctrl->dag_len  = len + 1u;
                        if (max_idx > ctrl->max_sym_used) ctrl->max_sym_used = max_idx;
                        if (free_bi != NULL_IDX) {
                            gc_st_rel_cta_u64(&dag_intern[free_bi], GcEpochSlot::pack(ep, fp, len));
                        }
                        out_id = static_cast<int32_t>(len);
                    }
                }
                gc_st_rel_cta_u32(&ctrl->dag_lock, 0u);
                done = true;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(ns);
                if (ns < 512u) ns <<= 1;
#endif
            }
        }
        return out_id;
        }
    }

    __host__ __device__ __forceinline__ uint32_t dag_max_idx(int32_t w) const {
        if (w == RW_ID || w == RW_UNKNOWN) return 0u;
        return ld_dag(rw_abs_u32(w)).max_idx;
    }

    __host__ __device__ __forceinline__ bool dag_as_pow1_signed(int32_t w, int64_t& out) const {
        if (w == RW_ID) { out = 0LL; return true; }
        if (w == RW_UNKNOWN) return false;
        return ld_dag(rw_abs_u32(w)).as_pow1_signed(w < 0, out);
    }

    // Track 67D / 68F1 Certified `FixesGeOne` in `RankWordDAG`:
    // Sound by `CanonicalQuotientGramCut.lean::theorem_zero_run_affine_shift_exact`:
    // `z_min >= 0 && z_delta == 0` implies `w(0^c :: tail) = 0^c :: tail` for ALL `c >= 1`,
    // i.e., `w(x) = x` for ALL `x >= 1` (`FixesGeOne(w)` including `w([0]) = [0]`)!
    __host__ __device__ __forceinline__ bool is_rw_fixes_ge_one(int32_t w) const {
        if (w == RW_ID) return true;
        if (w == RW_UNKNOWN || dag_nodes == nullptr) return false;
        bool inv = (w < 0);
        uint32_t aid = rw_abs_u32(w);
        RwNodeSlot nd = ld_dag(aid);
        uint8_t z_at1_bit = inv ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1;
        if ((nd.aff_flags & z_at1_bit) == 0u) return false;
        int64_t d0 = 0LL, p0 = 0LL;
        ld_aff(aid).z_aff_dir(inv, d0, p0);
        return (p0 != RT_AFF_OVF_I64 && p0 >= 0LL && d0 == 0LL);
    }

    __host__ __device__ __forceinline__ int32_t dag_atom(uint32_t e) const {
        if (e == 1u) return RW_X1;
        if (e > 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        return dag_intern_or_alloc_leaf(
            RW_KIND_ATOM, 1u, e, static_cast<uint64_t>(e),
            RwAffSlot{1LL, 0LL, -1LL, -1LL}
        );
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_pow1(int64_t k) const {
        if (k == 0LL) return RW_ID;
        if (k == 1LL) return RW_X1;
        if (k == -1LL) return RW_SHIFT1;
        if (k == (-9223372036854775807LL - 1LL)) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        uint64_t ak = (k < 0LL) ? static_cast<uint64_t>(-k) : static_cast<uint64_t>(k);
        RwAffSlot aff{};
        if (ak <= static_cast<uint64_t>(RT_AFF_LIMIT)) {
            int64_t ai = static_cast<int64_t>(ak);
            aff = RwAffSlot{ai, 0LL, -ai, -ai};
        } else {
            aff = RwAffSlot{RT_AFF_OVF_I64, RT_AFF_OVF_I64, RT_AFF_OVF_I64, RT_AFF_OVF_I64};
        }
        uint16_t wl = (ak > 65535ULL) ? 65535u : static_cast<uint16_t>(ak);
        int32_t wid = dag_intern_or_alloc_leaf(RW_KIND_POW1, wl, 1u, ak, aff);
        if (wid == RW_UNKNOWN) return RW_UNKNOWN;
        return (k < 0LL) ? -wid : wid;
    }

    __host__ __device__ __forceinline__ int32_t dag_shift(int32_t k) const {
        return dag_pow1(-static_cast<int64_t>(k));
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_cat_raw_loaded(
        int32_t u, RwNodeSlot nu, int32_t v, RwNodeSlot nv
    ) const {
        if (ctrl == nullptr || dag_nodes == nullptr) return RW_UNKNOWN;
        int32_t neg_v = -v;
        int32_t neg_u = -u;
        bool use_fwd = (u < neg_v) || (u == neg_v && v <= neg_u);
        int32_t cu  = use_fwd ? u : neg_v;
        int32_t cv  = use_fwd ? v : neg_u;
        bool flip   = !use_fwd;
        uint32_t mcu = use_fwd ? nu.max_idx : nv.max_idx;
        uint32_t mcv = use_fwd ? nv.max_idx : nu.max_idx;

        uint64_t packed = RwNodeSlot::pack_cat(cu, cv);
        uint64_t h = hash_dag_node(RW_KIND_CAT, packed);
        uint16_t ep = ctrl->dag_epoch;
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = ctrl->dag_mask;
        uint32_t start = static_cast<uint32_t>(h) & mask;

        if constexpr (SL) {
            uint32_t free_bi_sl = NULL_IDX;
            for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
                uint32_t bi = (start + step) & mask;
                uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                if (GcEpochSlot::unpack_ep(raw) != ep) {
                    free_bi_sl = bi;
                    break;
                }
                if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                uint32_t val = GcEpochSlot::unpack_val(raw);
                RwNodeSlot n = ld_dag(val);
                if (n.kind == RW_KIND_CAT && n.uv_or_exp == packed) {
                    int32_t wid = static_cast<int32_t>(val);
                    return flip ? -wid : wid;
                }
            }

            RwAffSlot acu = ld_aff(rw_abs_u32(cu));
            RwAffSlot acv = ld_aff(rw_abs_u32(cv));
            int64_t tdu = 0LL, tpu = 0LL, tdv = 0LL, tpv = 0LL, td = 0LL, tp = 0LL;
            acu.top_aff_dir(cu < 0, tdu, tpu);
            acv.top_aff_dir(cv < 0, tdv, tpv);
            if (mcu > mcv) {
                td = tdu; tp = tpu;
            } else if (mcu < mcv) {
                td = tdv; tp = tpv;
            } else {
                RwAffSlot::aff_comp(tdu, tpu, tdv, tpv, td, tp);
            }
            int64_t zdu = 0LL, zpu = 0LL, zdv = 0LL, zpv = 0LL, zd = 0LL, zp = 0LL;
            acu.z_aff_dir(cu < 0, zdu, zpu);
            acv.z_aff_dir(cv < 0, zdv, zpv);
            RwAffSlot::aff_comp(zdu, zpu, zdv, zpv, zd, zp);

            uint32_t mx = (mcu >= mcv) ? mcu : mcv;
            uint32_t wl32 = static_cast<uint32_t>(nu.w_len) + static_cast<uint32_t>(nv.w_len);
            uint16_t wl = (wl32 > 65535u) ? 65535u : static_cast<uint16_t>(wl32);

            uint32_t len = ctrl->dag_len;
            if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                ctrl->dag_overflowed = 1u;
                ctrl->saturated = 1u;
                ctrl->rw_active = 0u;
                return RW_UNKNOWN;
            }
            RwAffSlot aff_new{td, tp, zd, zp};
            dag_nodes[len] = RwNodeSlot{RW_KIND_CAT, aff_new.pack_flags(), wl, mx, packed};
            dag_affs[len]  = aff_new;
            ctrl->dag_len  = len + 1u;
            if (mx > ctrl->max_sym_used) ctrl->max_sym_used = mx;
            if (free_bi_sl != NULL_IDX) {
                dag_intern[free_bi_sl] = GcEpochSlot::pack(ep, fp, len);
            }
            int32_t wid = static_cast<int32_t>(len);
            return flip ? -wid : wid;
        } else {
        for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_acq_cta_u64(&dag_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) break;
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            RwNodeSlot n = ld_dag(val);
            if (n.kind == RW_KIND_CAT && n.uv_or_exp == packed) {
                int32_t wid = static_cast<int32_t>(val);
                return flip ? -wid : wid;
            }
        }

        RwAffSlot acu = ld_aff(rw_abs_u32(cu));
        RwAffSlot acv = ld_aff(rw_abs_u32(cv));
        int64_t tdu = 0LL, tpu = 0LL, tdv = 0LL, tpv = 0LL, td = 0LL, tp = 0LL;
        acu.top_aff_dir(cu < 0, tdu, tpu);
        acv.top_aff_dir(cv < 0, tdv, tpv);
        if (mcu > mcv) {
            td = tdu; tp = tpu;
        } else if (mcu < mcv) {
            td = tdv; tp = tpv;
        } else {
            RwAffSlot::aff_comp(tdu, tpu, tdv, tpv, td, tp);
        }
        int64_t zdu = 0LL, zpu = 0LL, zdv = 0LL, zpv = 0LL, zd = 0LL, zp = 0LL;
        acu.z_aff_dir(cu < 0, zdu, zpu);
        acv.z_aff_dir(cv < 0, zdv, zpv);
        RwAffSlot::aff_comp(zdu, zpu, zdv, zpv, zd, zp);

        uint32_t mx = (mcu >= mcv) ? mcu : mcv;
        uint32_t wl32 = static_cast<uint32_t>(nu.w_len) + static_cast<uint32_t>(nv.w_len);
        uint16_t wl = (wl32 > 65535u) ? 65535u : static_cast<uint16_t>(wl32);

        int32_t out_wid = RW_UNKNOWN;
        bool done = false;
#ifdef __CUDA_ARCH__
        uint32_t ns = 32u;
#endif
        while (!done) {
            if (gc_ld_rlx_cta_u32(&ctrl->dag_lock) == 0u &&
                gc_cas_cta_u32(&ctrl->dag_lock, 0u, 1u) == 0u) {
                gc_fence_cta();
                uint32_t free_bi = NULL_IDX;
                int32_t found = 0;
                for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
                    uint32_t bi = (start + step) & mask;
                    uint64_t raw = gc_ld_ca_u64(&dag_intern[bi]);
                    if (GcEpochSlot::unpack_ep(raw) != ep) {
                        free_bi = bi;
                        break;
                    }
                    if (GcEpochSlot::unpack_fp(raw) != fp) continue;
                    uint32_t val = GcEpochSlot::unpack_val(raw);
                    RwNodeSlot n = ld_dag(val);
                    if (n.kind == RW_KIND_CAT && n.uv_or_exp == packed) {
                        found = static_cast<int32_t>(val);
                        break;
                    }
                }
                if (found != 0) {
                    out_wid = flip ? -found : found;
                } else {
                    uint32_t len = ctrl->dag_len;
                    if (len >= ctrl->dag_cap || len >= 0x7FFFFFFFu) {
                        ctrl->dag_overflowed = 1u;
                        ctrl->saturated = 1u;
                        gc_st_rel_cta_u32(&ctrl->rw_active, 0u);
                        out_wid = RW_UNKNOWN;
                    } else {
                        RwAffSlot aff_new{td, tp, zd, zp};
                        dag_nodes[len] = RwNodeSlot{RW_KIND_CAT, aff_new.pack_flags(), wl, mx, packed};
                        dag_affs[len]  = aff_new;
                        ctrl->dag_len  = len + 1u;
                        if (mx > ctrl->max_sym_used) ctrl->max_sym_used = mx;
                        if (free_bi != NULL_IDX) {
                            gc_st_rel_cta_u64(&dag_intern[free_bi], GcEpochSlot::pack(ep, fp, len));
                        }
                        int32_t wid = static_cast<int32_t>(len);
                        out_wid = flip ? -wid : wid;
                    }
                }
                gc_st_rel_cta_u32(&ctrl->dag_lock, 0u);
                done = true;
            } else {
#ifdef __CUDA_ARCH__
                __nanosleep(ns);
                if (ns < 512u) ns <<= 1;
#endif
            }
        }
        return out_wid;
        }
    }

    __host__ __device__ __forceinline__ int32_t dag_cat_raw(int32_t u, int32_t v) const {
        if (u == RW_UNKNOWN || v == RW_UNKNOWN) return RW_UNKNOWN;
        if (u == RW_ID) return v;
        if (v == RW_ID) return u;
        if (u == -v) return RW_ID;
        RwNodeSlot nu = ld_dag(rw_abs_u32(u));
        RwNodeSlot nv = ld_dag(rw_abs_u32(v));
        return dag_cat_raw_loaded(u, nu, v, nv);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_cat(int32_t u, int32_t v) const {
        if (u == RW_UNKNOWN || v == RW_UNKNOWN) return RW_UNKNOWN;
        for (int iter = 0; iter < 16; ++iter) {
            if (u == RW_ID) return v;
            if (v == RW_ID) return u;
            if (u == -v) return RW_ID;
            RwNodeSlot nu = ld_dag(rw_abs_u32(u));
            RwNodeSlot nv = ld_dag(rw_abs_u32(v));
            int64_t ku = 0, kv = 0;
            bool has_ku = nu.as_pow1_signed(u < 0, ku);
            bool has_kv = nv.as_pow1_signed(v < 0, kv);
            if (has_ku && has_kv) {
                int64_t sum = 0;
                if (gc_chk_add_i64(ku, kv, sum)) return dag_pow1(sum);
                ctrl->dag_overflowed = 1u;
                mark_saturated();
                return RW_UNKNOWN;
            }
            bool su = (nu.kind == RW_KIND_CAT);
            bool sv = (nv.kind == RW_KIND_CAT);
            int32_t ul = 0, ur = 0, vl = 0, vr = 0;
            if (su) {
                if (u > 0) { ul = nu.u(); ur = nu.v(); }
                else { ul = -nu.v(); ur = -nu.u(); }
            }
            if (sv) {
                if (v > 0) { vl = nv.u(); vr = nv.v(); }
                else { vl = -nv.v(); vr = -nv.u(); }
            }
            if (su && sv) {
                if (ur == -vl) { u = ul; v = vr; continue; }
                int64_t kur = 0, kvl = 0, sum = 0;
                if (dag_as_pow1_signed(ur, kur) && dag_as_pow1_signed(vl, kvl) &&
                    gc_chk_add_i64(kur, kvl, sum)) {
                    if (sum == 0LL) { u = ul; v = vr; continue; }
                    int32_t mid = dag_pow1(sum);
                    if (mid == RW_UNKNOWN) return RW_UNKNOWN;
                    u = dag_cat_raw(ul, mid);
                    v = vr;
                    if (u == RW_UNKNOWN) return RW_UNKNOWN;
                    continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else if (su) {
                if (ur == -v) return ul;
                int64_t kur = 0, sum = 0;
                if (has_kv && dag_as_pow1_signed(ur, kur) && gc_chk_add_i64(kur, kv, sum)) {
                    int32_t merged = dag_pow1(sum);
                    if (merged == RW_UNKNOWN) return RW_UNKNOWN;
                    u = ul; v = merged; continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else if (sv) {
                if (u == -vl) return vr;
                int64_t kvl = 0, sum = 0;
                if (has_ku && dag_as_pow1_signed(vl, kvl) && gc_chk_add_i64(ku, kvl, sum)) {
                    int32_t merged = dag_pow1(sum);
                    if (merged == RW_UNKNOWN) return RW_UNKNOWN;
                    u = merged; v = vr; continue;
                }
                return dag_cat_raw_loaded(u, nu, v, nv);
            } else {
                return dag_cat_raw_loaded(u, nu, v, nv);
            }
        }
        return dag_cat_raw(u, v);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_alloc_beta_bridge(int32_t w) const {
        if (w == RW_UNKNOWN) return RW_UNKNOWN;
        if (w == RW_ID) return RW_X1;
        int64_t k = 0;
        if (dag_as_pow1_signed(w, k) && k >= 0LL) {
            int64_t kp1 = 0;
            if (gc_chk_add_i64(k, 1LL, kp1)) return dag_pow1(kp1);
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        uint32_t mx = dag_max_idx(w);
        uint32_t base = (mx >= 1u) ? mx : 1u;
        if (base >= 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        int32_t a = dag_atom(base + 1u);
        return dag_cat(a, w);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t dag_alloc_ln_addr(int32_t u) const {
        if (u == RW_UNKNOWN) return RW_UNKNOWN;
        uint32_t mx = dag_max_idx(u);
        uint32_t base = (mx >= 1u) ? mx : 1u;
        if (base >= 0x7FFFFFFFu) {
            ctrl->dag_overflowed = 1u;
            mark_saturated();
            return RW_UNKNOWN;
        }
        int32_t a = dag_atom(base + 1u);
        if (a == RW_UNKNOWN) return RW_UNKNOWN;
        return dag_cat(u, -a);
    }

    // -------------------------------------------------------------------------
    // 2. O(1) Independent Table Flush, Soft-Clear & Union-Find Canonicalization
    //    (All functions in Sec. 2..6 execute exclusively under `ctrl->rt_lock`!)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE void flush_rt_table_only() const {
        if (ctrl->rt_table_epoch >= RT_EPOCH12_MASK) {
            uint32_t cap = ctrl->rt_heads_cap;
            for (uint32_t i = 0u; i < cap; ++i) {
                rt_heads[i] = RtHeadSlot{0ULL};
                if (rt_gate_misses != nullptr) rt_gate_misses[i] = 0u;
            }
            ctrl->rt_table_epoch = 1u;
        } else {
            ctrl->rt_table_epoch += 1u;
        }
        ctrl->rt_rec_len = 0u;
        ctrl->diag_rt_active_gates = 0u;
        ctrl->diag_table_flushes += 1ULL;
    }

    __host__ __device__ IN4IN_NOINLINE void soft_clear_pools() const {
        if (ctrl->has_canon_unions != 0u) {
            uint32_t lim = ctrl->canon_dirty_max + 1u;
            if (lim > ctrl->rope_cap) lim = ctrl->rope_cap;
            for (uint32_t i = 0u; i < lim; ++i) canon_parent[i] = 0u;
            ctrl->has_canon_unions = 0u;
            ctrl->canon_dirty_max = 0u;
        }
        if (ctrl->intern_epoch == 0xFFFFu) {
            uint32_t n = ctrl->rope_mask + 1u;
            for (uint32_t i = 0u; i < n; ++i) rope_intern[i] = 0ULL;
            ctrl->intern_epoch = 1u;
        } else {
            ctrl->intern_epoch = static_cast<uint16_t>(ctrl->intern_epoch + 1u);
        }
        if (ctrl->rt_epoch == 0xFFFFFFFFu) {
            uint32_t zn = ctrl->zero_eval_mask + 1u;
            for (uint32_t i = 0u; i < zn; ++i) zero_eval_memo[i].epoch = 0u;
            uint32_t en = ctrl->eq_memo_mask + 1u;
            for (uint32_t i = 0u; i < en; ++i) eq_memo[i].epoch = 0u;
            if (ljump_cache != nullptr) {
                uint32_t ln = ctrl->ljump_mask + 1u;
                for (uint32_t i = 0u; i < ln; ++i) ljump_cache[i].epoch = 0u;
            }
            ctrl->rt_epoch = 1u;
        } else {
            ctrl->rt_epoch += 1u;
        }
        if (ctrl->rt_table_epoch >= RT_EPOCH12_MASK) {
            uint32_t cap = ctrl->rt_heads_cap;
            for (uint32_t i = 0u; i < cap; ++i) {
                rt_heads[i] = RtHeadSlot{0ULL};
                if (rt_gate_misses != nullptr) rt_gate_misses[i] = 0u;
            }
            ctrl->rt_table_epoch = 1u;
        } else {
            ctrl->rt_table_epoch += 1u;
        }
        ctrl->rope_len = DAG_ROPE_BASE_LEN;
        ctrl->ljump_len = 0u;
        ctrl->last_run_x = DAG_RID_EMPTY;
        ctrl->last_run_nxt = DAG_SYM_INF;
        ctrl->has_zero_memo = 0u;
        ctrl->diag_rt_active_gates = 0u;
        ctrl->rt_rec_len = 0u;
        for (uint32_t i = 0u; i < DAG_SYM_LUT_LEN; ++i) {
            ctrl->run1_lut[i]    = 0u;
            ctrl->pair_0e_lut[i] = 0u;
            ctrl->pair_e0_lut[i] = 0u;
        }
        ctrl->run1_lut[0] = DAG_RID_ZERO;
        ctrl->diag_soft_clears += 1ULL;
    }

    __host__ __device__ __forceinline__ uint32_t find_canon(uint32_t u) const {
        if (ctrl->has_canon_unions == 0u || u < DAG_ROPE_BASE_LEN) return u;
        uint32_t p = gc_ld_ca_u32(&canon_parent[u]);
        if (p == 0u) return u;
        while (true) {
            uint32_t gp = gc_ld_ca_u32(&canon_parent[p]);
            if (gp == 0u) return p;
            canon_parent[u] = gp;
            u = p;
            p = gp;
        }
    }

    __host__ __device__ __forceinline__ void union_canon(uint32_t u, uint32_t v) const {
        if (u == DAG_RID_EMPTY || v == DAG_RID_EMPTY) return;
        uint32_t ru = find_canon(u);
        uint32_t rv = find_canon(v);
        if (ru == rv) return;
        uint8_t hu = ld_rope_lkh(ru).height();
        uint8_t hv = ld_rope_lkh(rv).height();
        uint32_t child = 0u;
        if (hu < hv || (hu == hv && ru < rv)) {
            canon_parent[rv] = ru;
            child = rv;
        } else {
            canon_parent[ru] = rv;
            child = ru;
        }
        ctrl->has_canon_unions = 1u;
        if (child > ctrl->canon_dirty_max) ctrl->canon_dirty_max = child;
    }

    __host__ __device__ __forceinline__ uint32_t ljump_slot(uint32_t u) const {
        return (u * 0x9e3779b1u) & ctrl->ljump_mask;
    }

    // Zero-overhead read-only probe of 32B epoch-stamped `DagJumpNode` cache (NEVER walks on miss!)
    __host__ __device__ __forceinline__ bool peek_ljump(uint32_t u, DagJumpNode& out_jn) const {
        if (ljump_cache == nullptr) return false;
        DagJumpNode cur_e = ld_ljump(ljump_slot(u));
        if (cur_e.epoch == ctrl->rt_epoch && cur_e.rid == u) {
            out_jn = cur_e;
            return true;
        }
        return false;
    }

    __host__ __device__ __forceinline__ void store_ljump(
        uint32_t u, uint32_t levels, uint32_t t0, uint32_t t1, uint32_t t2, uint32_t t3, uint32_t t4
    ) const {
        if (ljump_cache == nullptr || levels < 2u) return;
        ljump_cache[ljump_slot(u)] = DagJumpNode{ctrl->rt_epoch, u, levels, {t0, t1, t2, t3, t4}};
        ctrl->ljump_len += 1u;
    }

    // Builds or fetches 32B epoch-stamped binary-lifting entry (`2^1..2^5` left hops) for `height >= 48`.
    // Uses 100% scalar registers (`t0..t4`) -> ZERO local-memory spills (`LOCAL: 0`)!
    __host__ __device__ IN4IN_NOINLINE bool get_or_build_ljump(uint32_t u, DagJumpNode& out_jn) const {
        if (ljump_cache == nullptr) return false;
        uint32_t slot = ljump_slot(u);
        uint32_t ep = ctrl->rt_epoch;
        DagJumpNode cur_e = ld_ljump(slot);
        if (cur_e.epoch == ep && cur_e.rid == u) {
            out_jn = cur_e;
            return true;
        }
        uint32_t t0 = 0u, t1 = 0u, t2 = 0u, t3 = 0u, t4 = 0u;
        uint32_t cur = u;
        uint32_t step = 0u;
        uint32_t levels = 0u;
        while (step < 32u) {
            DagRopeLenKH lkh = ld_rope_lkh(cur);
            if (lkh.kind() != DAG_ROPE_CAT) break;
            cur = ld_rope_a(cur);
            ++step;
            if (step == 2u)       { t0 = cur; levels = 1u; }
            else if (step == 4u)  { t1 = cur; levels = 2u; }
            else if (step == 8u)  { t2 = cur; levels = 3u; }
            else if (step == 16u) { t3 = cur; levels = 4u; }
            else if (step == 32u) { t4 = cur; levels = 5u; }
        }
        if (levels == 0u) return false;
        DagJumpNode node{ep, u, levels, {t0, t1, t2, t3, t4}};
        ljump_cache[slot] = node;
        ctrl->ljump_len += 1u;
        out_jn = node;
        return true;
    }

    // -------------------------------------------------------------------------
    // 3. Persistent AVL-Balanced RLE-Normal `DagRope` Primitives (100% Iterative!)
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static uint64_t hash_run(uint32_t sym, uint64_t cnt) {
        uint64_t x = (static_cast<uint64_t>(DAG_ROPE_RUN) << 56) ^
                     (static_cast<uint64_t>(sym) * 0x9e3779b97f4a7c15ULL) ^
                     (cnt * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 29);
    }

    __host__ __device__ __forceinline__ static uint64_t hash_cat(uint32_t l, uint32_t r) {
        uint64_t x = (static_cast<uint64_t>(DAG_ROPE_CAT) << 56) ^
                     (static_cast<uint64_t>(l) * 0x9e3779b97f4a7c15ULL) ^
                     (static_cast<uint64_t>(r) * 0xbf58476d1ce4e5b9ULL);
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 29);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t mk_run_slow(uint32_t sym, uint64_t cnt, uint32_t& out_id) const {
        uint64_t h = hash_run(sym, cnt);
        uint16_t ep = ctrl->intern_epoch;
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = ctrl->rope_mask;
        uint32_t start = static_cast<uint32_t>(h) & mask;
        uint32_t free_bi = NULL_IDX;
        for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_ca_u64(&rope_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) {
                free_bi = bi;
                break;
            }
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            DagRopeLenKH lkh = ld_rope_lkh(val);
            if (lkh.kind() == DAG_ROPE_RUN) {
                DagRopeHead hd = ld_rope_head(val);
                if (hd.a == sym && hd.first_cnt == cnt) {
                    out_id = val;
                    return RT_ERR_OK;
                }
            }
        }
        uint32_t rlen = ctrl->rope_len;
        if (rlen >= ctrl->rope_cap) {
            ctrl->diag_pool_ovf += 1ULL;
            return RT_ERR_POOL_FULL;
        }
        uint64_t g = 0ULL, p1 = 1ULL;
        rt_run_geom_and_pow_p1(cnt, g, p1);
        uint64_t h1 = mul_mod_p1(static_cast<uint64_t>(sym) + 1ULL, g);
        uint64_t lo = 0ULL, hi = 0ULL;
        DagRopeSlot::pack_len_hi_kh(RtU128::from_u64(cnt), 1u, DAG_ROPE_RUN, lo, hi);
        ropes[rlen] = DagRopeSlot{lo, hi, cnt, sym, sym, cnt, sym, 0u, h1, p1};
        ctrl->rope_len = rlen + 1u;
        if (free_bi != NULL_IDX) {
            rope_intern[free_bi] = GcEpochSlot::pack(ep, fp, rlen);
        }
        if (1u > ctrl->diag_rt_max_h) ctrl->diag_rt_max_h = 1u;
        out_id = rlen;
        return RT_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t mk_run(uint32_t sym, uint64_t cnt, uint32_t& out_id) const {
        if (cnt == 0ULL) { out_id = DAG_RID_EMPTY; return RT_ERR_OK; }
        if (sym == 0u && cnt <= DAG_Z_LUT_MAX) { out_id = static_cast<uint32_t>(cnt); return RT_ERR_OK; }
        if (cnt == 1ULL && sym < DAG_SYM_LUT_LEN) {
            uint32_t c = ctrl->run1_lut[sym];
            if (c != 0u) { out_id = c; return RT_ERR_OK; }
            int32_t err = mk_run_slow(sym, 1ULL, out_id);
            if (err == RT_ERR_OK) ctrl->run1_lut[sym] = out_id;
            return err;
        }
        return mk_run_slow(sym, cnt, out_id);
    }

    __host__ __device__ IN4IN_NOINLINE int32_t mk_cat_raw(uint32_t l, uint32_t r, uint32_t& out_id) const {
        uint64_t h = hash_cat(l, r);
        uint16_t ep = ctrl->intern_epoch;
        uint16_t fp = static_cast<uint16_t>(h >> 48);
        uint32_t mask = ctrl->rope_mask;
        uint32_t start = static_cast<uint32_t>(h) & mask;
        uint32_t free_bi = NULL_IDX;
        for (uint32_t step = 0u; step < DAG_HASH_MAX_PROBE; ++step) {
            uint32_t bi = (start + step) & mask;
            uint64_t raw = gc_ld_ca_u64(&rope_intern[bi]);
            if (GcEpochSlot::unpack_ep(raw) != ep) {
                free_bi = bi;
                break;
            }
            if (GcEpochSlot::unpack_fp(raw) != fp) continue;
            uint32_t val = GcEpochSlot::unpack_val(raw);
            if (ld_rope_a(val) == l && ld_rope_b(val) == r && r != DAG_RID_EMPTY) {
                out_id = val;
                return RT_ERR_OK;
            }
        }
        uint32_t rlen = ctrl->rope_len;
        if (rlen >= ctrl->rope_cap) {
            ctrl->diag_pool_ovf += 1ULL;
            return RT_ERR_POOL_FULL;
        }
        DagRopeLenKH lkhl = ld_rope_lkh(l);
        DagRopeLenKH lkhr = ld_rope_lkh(r);
        RtU128 ln{};
        if (!RtU128::add_checked_118(lkhl.len(), lkhr.len(), ln)) return RT_ERR_OVERFLOW;
        uint8_t hl = lkhl.height();
        uint8_t hr = lkhr.height();
        uint8_t mh = (hl >= hr) ? hl : hr;
        if (mh >= static_cast<uint8_t>(DAG_MAX_ROPE_HEIGHT - 1u)) return RT_ERR_OVERFLOW;
        uint8_t ht = static_cast<uint8_t>(mh + 1u);
        DagRopeHead hdl = ld_rope_head(l);
        DagRopeEnd  edr = ld_rope_end(r);
        DagRopeHash hsl = ld_rope_hash(l);
        DagRopeHash hsr = ld_rope_hash(r);
        uint64_t pr1 = hsr.p1;
        uint64_t hv1 = add_mod_p1(mul_mod_p1(hsl.h1, pr1), hsr.h1);
        uint64_t pw1 = mul_mod_p1(hsl.p1, pr1);
        uint64_t lo = 0ULL, hi = 0ULL;
        DagRopeSlot::pack_len_hi_kh(ln, ht, DAG_ROPE_CAT, lo, hi);
        ropes[rlen] = DagRopeSlot{
            lo, hi, hdl.first_cnt, hdl.first_sym, l, edr.last_cnt, edr.last_sym, r, hv1, pw1
        };
        ctrl->rope_len = rlen + 1u;
        if (free_bi != NULL_IDX) {
            rope_intern[free_bi] = GcEpochSlot::pack(ep, fp, rlen);
        }
        if (static_cast<uint32_t>(ht) > ctrl->diag_rt_max_h) ctrl->diag_rt_max_h = static_cast<uint32_t>(ht);
        out_id = rlen;
        return RT_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t atom_ids(
        uint32_t e, uint32_t& out_re, uint32_t& out_r0e, uint32_t& out_re0
    ) const {
        int32_t err = mk_run(e, 1ULL, out_re);
        if (err != RT_ERR_OK) return err;
        if (e < DAG_SYM_LUT_LEN) {
            uint32_t r0e = ctrl->pair_0e_lut[e];
            if (r0e == 0u) {
                err = mk_cat_raw(DAG_RID_ZERO, out_re, r0e);
                if (err != RT_ERR_OK) return err;
                ctrl->pair_0e_lut[e] = r0e;
            }
            uint32_t re0 = ctrl->pair_e0_lut[e];
            if (re0 == 0u) {
                err = mk_cat_raw(out_re, DAG_RID_ZERO, re0);
                if (err != RT_ERR_OK) return err;
                ctrl->pair_e0_lut[e] = re0;
            }
            out_r0e = r0e;
            out_re0 = re0;
            return RT_ERR_OK;
        }
        err = mk_cat_raw(DAG_RID_ZERO, out_re, out_r0e);
        if (err != RT_ERR_OK) return err;
        return mk_cat_raw(out_re, DAG_RID_ZERO, out_re0);
    }

    __host__ __device__ __forceinline__ int32_t balance_inline(uint32_t l, uint32_t r, uint32_t& out_id) const {
        uint8_t hl = ld_rope_lkh(l).height();
        uint8_t hr = ld_rope_lkh(r).height();
        if (hl > hr + 1u) {
            uint32_t ll = ld_rope_a(l), lr = ld_rope_b(l);
            if (ld_rope_lkh(ll).height() >= ld_rope_lkh(lr).height()) {
                uint32_t nr2 = 0u;
                int32_t err = mk_cat_raw(lr, r, nr2);
                if (err != RT_ERR_OK) return err;
                return mk_cat_raw(ll, nr2, out_id);
            }
            uint32_t lrl = ld_rope_a(lr), lrr = ld_rope_b(lr);
            uint32_t c1 = 0u, c2 = 0u;
            int32_t err = mk_cat_raw(ll, lrl, c1);
            if (err != RT_ERR_OK) return err;
            err = mk_cat_raw(lrr, r, c2);
            if (err != RT_ERR_OK) return err;
            return mk_cat_raw(c1, c2, out_id);
        }
        if (hr > hl + 1u) {
            uint32_t rl = ld_rope_a(r), rr = ld_rope_b(r);
            if (ld_rope_lkh(rr).height() >= ld_rope_lkh(rl).height()) {
                uint32_t nl2 = 0u;
                int32_t err = mk_cat_raw(l, rl, nl2);
                if (err != RT_ERR_OK) return err;
                return mk_cat_raw(nl2, rr, out_id);
            }
            uint32_t rll = ld_rope_a(rl), rlr = ld_rope_b(rl);
            uint32_t c1 = 0u, c2 = 0u;
            int32_t err = mk_cat_raw(l, rll, c1);
            if (err != RT_ERR_OK) return err;
            err = mk_cat_raw(rlr, rr, c2);
            if (err != RT_ERR_OK) return err;
            return mk_cat_raw(c1, c2, out_id);
        }
        return mk_cat_raw(l, r, out_id);
    }

    // 100% Iterative Stackless AVL `join_disjoint` (ZERO recursion!)
    __host__ __device__ IN4IN_NOINLINE int32_t join_disjoint(uint32_t u, uint32_t v, uint32_t& out_id) const {
        if (u == DAG_RID_EMPTY) { out_id = v; return RT_ERR_OK; }
        if (v == DAG_RID_EMPTY) { out_id = u; return RT_ERR_OK; }
        uint32_t sp = 0u;
        while (true) {
            uint8_t hu = ld_rope_lkh(u).height();
            uint8_t hv = ld_rope_lkh(v).height();
            if (hu > hv + 1u) {
                if (sp >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                st_jframe(sp++, RtJoinFrame{0u, {0u, 0u, 0u}, ld_rope_a(u)});
                u = ld_rope_b(u);
            } else if (hv > hu + 1u) {
                if (sp >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                st_jframe(sp++, RtJoinFrame{1u, {0u, 0u, 0u}, ld_rope_b(v)});
                v = ld_rope_a(v);
            } else {
                break;
            }
        }
        uint32_t acc = 0u;
        int32_t err = mk_cat_raw(u, v, acc);
        if (err != RT_ERR_OK) return err;
        while (sp > 0u) {
            RtJoinFrame fr = ld_jframe(--sp);
            if (fr.side == 0u) err = balance_inline(fr.sibling, acc, acc);
            else               err = balance_inline(acc, fr.sibling, acc);
            if (err != RT_ERR_OK) return err;
        }
        out_id = acc;
        return RT_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t join_disjoint_fast(uint32_t u, uint32_t v, uint32_t& out_id) const {
        if (u == DAG_RID_EMPTY) { out_id = v; return RT_ERR_OK; }
        if (v == DAG_RID_EMPTY) { out_id = u; return RT_ERR_OK; }
        uint8_t hu = ld_rope_lkh(u).height();
        uint8_t hv = ld_rope_lkh(v).height();
        if (hu <= hv + 1u && hv <= hu + 1u) {
            return mk_cat_raw(u, v, out_id);
        }
        return join_disjoint(u, v, out_id);
    }

    // 100% Iterative Stackless `drop_left_run`
    __host__ __device__ IN4IN_NOINLINE int32_t drop_left_run(uint32_t u, uint32_t& out_id) const {
        if (u == DAG_RID_EMPTY) { out_id = DAG_RID_EMPTY; return RT_ERR_OK; }
        uint32_t* dstk = get_drop_stk();
        uint32_t sp = 0u;
        while (ld_rope_lkh(u).kind() == DAG_ROPE_CAT) {
            if (sp >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
            dstk[sp++] = ld_rope_b(u);
            u = ld_rope_a(u);
        }
        uint32_t acc = DAG_RID_EMPTY;
        while (sp > 0u) {
            uint32_t r = ld_buf_u32(&dstk[--sp]);
            if (acc == DAG_RID_EMPTY) {
                acc = r;
            } else {
                int32_t err = balance_inline(acc, r, acc);
                if (err != RT_ERR_OK) return err;
            }
        }
        out_id = acc;
        return RT_ERR_OK;
    }

    // 100% Iterative Stackless `drop_right_run`
    __host__ __device__ IN4IN_NOINLINE int32_t drop_right_run(uint32_t u, uint32_t& out_id) const {
        if (u == DAG_RID_EMPTY) { out_id = DAG_RID_EMPTY; return RT_ERR_OK; }
        uint32_t* dstk = get_drop_stk();
        uint32_t sp = 0u;
        while (ld_rope_lkh(u).kind() == DAG_ROPE_CAT) {
            if (sp >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
            dstk[sp++] = ld_rope_a(u);
            u = ld_rope_b(u);
        }
        uint32_t acc = DAG_RID_EMPTY;
        while (sp > 0u) {
            uint32_t l = ld_buf_u32(&dstk[--sp]);
            if (acc == DAG_RID_EMPTY) {
                acc = l;
            } else {
                int32_t err = balance_inline(l, acc, acc);
                if (err != RT_ERR_OK) return err;
            }
        }
        out_id = acc;
        return RT_ERR_OK;
    }

    __host__ __device__ IN4IN_NOINLINE int32_t shift_first_cnt(uint32_t u, int64_t delta, uint32_t& out_id) const {
        if (delta == 0LL || u == DAG_RID_EMPTY) { out_id = u; return RT_ERR_OK; }
        DagRopeLenKH lkh0 = ld_rope_lkh(u);
        if (lkh0.kind() == DAG_ROPE_RUN) {
            DagRopeHead hd0 = ld_rope_head(u);
            uint64_t nc = 0ULL;
            if (!rt_u64_add_i64_pos(hd0.first_cnt, delta, nc)) return RT_ERR_OVERFLOW;
            return mk_run(hd0.a, nc, out_id);
        }
        uint32_t* ssp = get_shift_spine();
        uint32_t slen = 0u;
        uint32_t cur = u;
        while (true) {
            DagRopeLenKH lkh = ld_rope_lkh(cur);
            if (lkh.kind() == DAG_ROPE_CAT) {
                if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                ssp[slen++] = ld_rope_b(cur);
                cur = ld_rope_a(cur);
            } else {
                DagRopeHead rn = ld_rope_head(cur);
                uint64_t nc = 0ULL;
                if (!rt_u64_add_i64_pos(rn.first_cnt, delta, nc)) return RT_ERR_OVERFLOW;
                uint32_t acc = 0u;
                int32_t err = mk_run(rn.a, nc, acc);
                if (err != RT_ERR_OK) return err;
                while (slen > 0u) {
                    uint32_t r = ld_buf_u32(&ssp[--slen]);
                    err = mk_cat_raw(acc, r, acc);
                    if (err != RT_ERR_OK) return err;
                }
                out_id = acc;
                return RT_ERR_OK;
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t shift_last_cnt(uint32_t u, int64_t delta, uint32_t& out_id) const {
        if (delta == 0LL || u == DAG_RID_EMPTY) { out_id = u; return RT_ERR_OK; }
        DagRopeLenKH lkh0 = ld_rope_lkh(u);
        if (lkh0.kind() == DAG_ROPE_RUN) {
            DagRopeHead hd0 = ld_rope_head(u);
            uint64_t nc = 0ULL;
            if (!rt_u64_add_i64_pos(hd0.first_cnt, delta, nc)) return RT_ERR_OVERFLOW;
            return mk_run(hd0.a, nc, out_id);
        }
        uint32_t* ssp = get_shift_spine();
        uint32_t slen = 0u;
        uint32_t cur = u;
        while (true) {
            DagRopeLenKH lkh = ld_rope_lkh(cur);
            if (lkh.kind() == DAG_ROPE_CAT) {
                if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                ssp[slen++] = ld_rope_a(cur);
                cur = ld_rope_b(cur);
            } else {
                DagRopeHead rn = ld_rope_head(cur);
                uint64_t nc = 0ULL;
                if (!rt_u64_add_i64_pos(rn.first_cnt, delta, nc)) return RT_ERR_OVERFLOW;
                uint32_t acc = 0u;
                int32_t err = mk_run(rn.a, nc, acc);
                if (err != RT_ERR_OK) return err;
                while (slen > 0u) {
                    uint32_t l = ld_buf_u32(&ssp[--slen]);
                    err = mk_cat_raw(l, acc, acc);
                    if (err != RT_ERR_OK) return err;
                }
                out_id = acc;
                return RT_ERR_OK;
            }
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t concat(uint32_t u, uint32_t v, uint32_t& out_id) const {
        if (u == DAG_RID_EMPTY) { out_id = v; return RT_ERR_OK; }
        if (v == DAG_RID_EMPTY) { out_id = u; return RT_ERR_OK; }
        u = find_canon(u);
        v = find_canon(v);
        DagRopeEnd  eu = ld_rope_end(u);
        DagRopeHead hv = ld_rope_head(v);
        if (eu.last_sym == hv.first_sym) {
            uint32_t sym = eu.last_sym;
            uint64_t cnt = 0ULL;
            if (!gc_chk_add_u64(eu.last_cnt, hv.first_cnt, cnt)) return RT_ERR_OVERFLOW;
            uint8_t ku = ld_rope_lkh(u).kind();
            uint8_t kv = ld_rope_lkh(v).kind();
            if (ku == DAG_ROPE_RUN && kv == DAG_ROPE_RUN) {
                return mk_run(sym, cnt, out_id);
            }
            if (ku == DAG_ROPE_RUN) {
                if (eu.last_cnt <= 9223372036854775807ULL) {
                    return shift_first_cnt(v, static_cast<int64_t>(eu.last_cnt), out_id);
                }
            } else if (kv == DAG_ROPE_RUN && hv.first_cnt <= 9223372036854775807ULL) {
                return shift_last_cnt(u, static_cast<int64_t>(hv.first_cnt), out_id);
            }
            uint32_t mid = 0u, u_rem = 0u, v_rem = 0u, lm = 0u;
            int32_t err = mk_run(sym, cnt, mid);
            if (err != RT_ERR_OK) return err;
            err = drop_right_run(u, u_rem);
            if (err != RT_ERR_OK) return err;
            err = drop_left_run(v, v_rem);
            if (err != RT_ERR_OK) return err;
            err = join_disjoint_fast(u_rem, mid, lm);
            if (err != RT_ERR_OK) return err;
            return join_disjoint_fast(lm, v_rem, out_id);
        }
        return join_disjoint_fast(u, v, out_id);
    }

    // 100% Iterative Stackless `drop_prefix` (uses `drop_pref_stk`, disjoint from `spine_buf`!)
    __host__ __device__ IN4IN_NOINLINE int32_t drop_prefix(uint32_t u, RtU128 k, uint32_t& out_id) const {
        uint32_t* dpstk = get_drop_pref_stk();
        uint32_t sp = 0u;
        uint32_t acc = DAG_RID_EMPTY;
        while (true) {
            if (k.is_zero()) { acc = u; break; }
            DagRopeLenKH lkh = ld_rope_lkh(u);
            RtU128 ln = lkh.len();
            if (k == ln) { acc = DAG_RID_EMPTY; break; }
            DagRopeHead hd = ld_rope_head(u);
            if (lkh.kind() == DAG_ROPE_RUN) {
                RtU128 rem = RtU128::sub(ln, k);
                if (!rem.fits_u64()) return RT_ERR_OVERFLOW;
                int32_t err = mk_run(hd.a, rem.lo, acc);
                if (err != RT_ERR_OK) return err;
                break;
            }
            RtU128 fc = RtU128::from_u64(hd.first_cnt);
            if (k < fc && k.hi == 0ULL && k.lo <= 9223372036854775807ULL) {
                int32_t err = shift_first_cnt(u, -static_cast<int64_t>(k.lo), acc);
                if (err != RT_ERR_OK) return err;
                break;
            }
            if (k == fc) {
                int32_t err = drop_left_run(u, acc);
                if (err != RT_ERR_OK) return err;
                break;
            }
            uint32_t l = hd.a;
            uint32_t r = ld_rope_b(u);
            RtU128 ll = ld_rope_lkh(l).len();
            if (k == ll) { acc = r; break; }
            if (k < ll) {
                if (sp >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                dpstk[sp++] = r;
                u = l;
            } else {
                k = RtU128::sub(k, ll);
                u = r;
            }
        }
        while (sp > 0u) {
            uint32_t r = ld_buf_u32(&dpstk[--sp]);
            int32_t err = join_disjoint_fast(acc, r, acc);
            if (err != RT_ERR_OK) return err;
        }
        out_id = acc;
        return RT_ERR_OK;
    }

    // Strictly O(H) height-matched spine splice (`concat(head, cur_rem ++ spine_buf[slen-1..0])`)
    __host__ __device__ IN4IN_NOINLINE int32_t splice_head_and_spine(
        uint32_t head, uint32_t cur_rem, uint32_t slen, uint32_t& out_id
    ) const {
        uint32_t* sbuf = get_spine_buf();
        if (head == DAG_RID_EMPTY) {
            uint32_t xs = cur_rem;
            for (uint32_t i = slen; i > 0u; --i) {
                int32_t err = join_disjoint_fast(xs, ld_buf_u32(&sbuf[i - 1u]), xs);
                if (err != RT_ERR_OK) return err;
            }
            out_id = xs;
            return RT_ERR_OK;
        }
        uint8_t h_head = ld_rope_lkh(head).height();
        uint32_t xs = DAG_RID_EMPTY;
        uint32_t next_i = slen;
        if (cur_rem != DAG_RID_EMPTY) {
            xs = cur_rem;
        } else if (slen > 0u) {
            next_i = slen - 1u;
            xs = ld_buf_u32(&sbuf[next_i]);
        } else {
            out_id = head;
            return RT_ERR_OK;
        }
        while (next_i > 0u && ld_rope_lkh(xs).height() < h_head) {
            --next_i;
            int32_t err = join_disjoint_fast(xs, ld_buf_u32(&sbuf[next_i]), xs);
            if (err != RT_ERR_OK) return err;
        }
        uint32_t out = 0u;
        int32_t err = concat(head, xs, out);
        if (err != RT_ERR_OK) return err;
        while (next_i > 0u) {
            --next_i;
            err = join_disjoint_fast(out, ld_buf_u32(&sbuf[next_i]), out);
            if (err != RT_ERR_OK) return err;
        }
        out_id = out;
        return RT_ERR_OK;
    }

    // Single-pass O(H) height-matched prefix replacement: exact `concat(head, drop_prefix(body, k))`
    __host__ __device__ IN4IN_NOINLINE int32_t replace_prefix(
        uint32_t body, RtU128 k, uint32_t head, uint32_t& out_id
    ) const {
        if (k.is_zero()) return concat(head, body, out_id);
        if (head == DAG_RID_EMPTY) return drop_prefix(body, k, out_id);
        body = find_canon(body);
        head = find_canon(head);
        DagRopeLenKH lkhb = ld_rope_lkh(body);
        RtU128 blen = lkhb.len();
        if (k == blen) { out_id = head; return RT_ERR_OK; }

        DagRopeHead hdb = ld_rope_head(body);
        DagRopeHead hdh = ld_rope_head(head);
        if (k.hi == 0ULL && k.lo < hdb.first_cnt &&
            ld_rope_lkh(head).kind() == DAG_ROPE_RUN && hdh.a == hdb.first_sym) {
            if (hdh.first_cnt >= k.lo) {
                uint64_t diff = hdh.first_cnt - k.lo;
                if (diff <= 9223372036854775807ULL) {
                    return shift_first_cnt(body, static_cast<int64_t>(diff), out_id);
                }
            } else {
                uint64_t diff = k.lo - hdh.first_cnt;
                if (diff <= 9223372036854775807ULL) {
                    return shift_first_cnt(body, -static_cast<int64_t>(diff), out_id);
                }
            }
        }
        uint32_t* sbuf = get_spine_buf();
        uint32_t cur = body;
        uint32_t slen = 0u;
        DagRopeLenKH cur_lkh = lkhb;
        RtU128 cur_len = blen;
        while (cur_len > k) {
            if (cur_lkh.kind() != DAG_ROPE_CAT) break;
            uint32_t l = ld_rope_a(cur);
            DagRopeLenKH llkh = ld_rope_lkh(l);
            RtU128 ll = llkh.len();
            if (ll < k) break;
            if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
            sbuf[slen++] = ld_rope_b(cur);
            cur = l;
            cur_lkh = llkh;
            cur_len = ll;
        }
        uint32_t cur_rem = DAG_RID_EMPTY;
        if (cur_len != k) {
            int32_t err = drop_prefix(cur, k, cur_rem);
            if (err != RT_ERR_OK) return err;
        }
        return splice_head_and_spine(head, cur_rem, slen, out_id);
    }

    // Reference un-jumped `char_at_naive` (oracle for E6b GPU `DagJumpNode` verification!)
    __host__ __device__ __forceinline__ uint32_t char_at_naive(uint32_t u, RtU128 idx) const {
        if (u == DAG_RID_EMPTY) return DAG_SYM_INF;
        DagRopeLenKH lkh0 = ld_rope_lkh(u);
        if (idx >= lkh0.len()) return DAG_SYM_INF;
        uint32_t cur = u;
        RtU128 rem = idx;
        while (true) {
            DagRopeLenKH lkh = ld_rope_lkh(cur);
            uint32_t l = ld_rope_a(cur);
            if (lkh.kind() != DAG_ROPE_CAT) return l;
            RtU128 ll = ld_rope_lkh(l).len();
            if (rem < ll) {
                cur = l;
            } else {
                rem = RtU128::sub(rem, ll);
                cur = ld_rope_b(cur);
            }
        }
    }

    // Fast `char_at_fast` with O(1) `first_cnt` shortcut + O(1) right-boundary exit + 32B `DagJumpNode` binary-lifting!
    // Unrolled 5-level jump check keeps 100% of `DagJumpNode` in scalar registers (`LOCAL: 0`)!
    __host__ __device__ __forceinline__ uint32_t char_at_fast(uint32_t u, RtU128 idx) const {
        if (u == DAG_RID_EMPTY) return DAG_SYM_INF;
        DagRopeLenKH lkh = ld_rope_lkh(u);
        if (idx >= lkh.len()) return DAG_SYM_INF;
        DagRopeHead hd0 = ld_rope_head(u);
        if (idx < RtU128::from_u64(hd0.first_cnt)) return hd0.first_sym;
        uint32_t cur = u;
        RtU128 rem = idx;
        uint32_t l = hd0.a;
        while (true) {
            if (lkh.kind() != DAG_ROPE_CAT) return l;
            RtU128 ll = ld_rope_lkh(l).len();
            if (rem < ll) {
                if (lkh.height() >= DAG_LJUMP_MIN_HEIGHT && ljump_cache != nullptr) {
                    DagJumpNode jn{};
                    if (get_or_build_ljump(cur, jn)) {
                        if (jn.levels >= 5u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[4]); if (rem < tl.len()) { cur = jn.tgt[4]; lkh = tl; l = ld_rope_a(cur); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 4u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[3]); if (rem < tl.len()) { cur = jn.tgt[3]; lkh = tl; l = ld_rope_a(cur); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 3u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[2]); if (rem < tl.len()) { cur = jn.tgt[2]; lkh = tl; l = ld_rope_a(cur); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 2u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[1]); if (rem < tl.len()) { cur = jn.tgt[1]; lkh = tl; l = ld_rope_a(cur); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 1u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[0]); if (rem < tl.len()) { cur = jn.tgt[0]; lkh = tl; l = ld_rope_a(cur); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    }
                }
                cur = l;
            } else {
                rem = RtU128::sub(rem, ll);
                cur = ld_rope_b(cur);
                if (rem.is_zero()) return ld_rope_first_sym(cur);
            }
            lkh = ld_rope_lkh(cur);
            l = ld_rope_a(cur);
        }
    }

    // Sector-0-only `ljump`-accelerated left-spine descent to find `x[x.first_cnt]`
    // Touches ZERO Sector-1 (`DagRopeSlot::b`) cache lines until the single leaf parent!
    __host__ __device__ IN4IN_NOINLINE uint32_t find_run_nxt_sector0(uint32_t x, DagRopeLenKH cur_lkh) const {
        uint32_t cur = x;
        while (true) {
            if (cur_lkh.height() >= DAG_LJUMP_MIN_HEIGHT && ljump_cache != nullptr) {
                DagJumpNode jn{};
                if (get_or_build_ljump(cur, jn)) {
                    if (jn.levels >= 5u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[4]); if (tl.kind() == DAG_ROPE_CAT) { cur = jn.tgt[4]; cur_lkh = tl; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 4u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[3]); if (tl.kind() == DAG_ROPE_CAT) { cur = jn.tgt[3]; cur_lkh = tl; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 3u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[2]); if (tl.kind() == DAG_ROPE_CAT) { cur = jn.tgt[2]; cur_lkh = tl; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 2u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[1]); if (tl.kind() == DAG_ROPE_CAT) { cur = jn.tgt[1]; cur_lkh = tl; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 1u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[0]); if (tl.kind() == DAG_ROPE_CAT) { cur = jn.tgt[0]; cur_lkh = tl; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                }
            }
            uint32_t l = ld_rope_a(cur);
            DagRopeLenKH llkh = ld_rope_lkh(l);
            if (llkh.kind() != DAG_ROPE_CAT) {
                return ld_rope_first_sym(ld_rope_b(cur));
            }
            cur = l;
            cur_lkh = llkh;
        }
    }

    __host__ __device__ __forceinline__ uint32_t char_at(uint32_t u, RtU128 idx) const {
        return char_at_fast(u, idx);
    }

    __host__ __device__ IN4IN_NOINLINE uint64_t prefix_hash(uint32_t u, RtU128 k) const {
        if (k.is_zero()) return 0ULL;
        uint64_t acc1 = 0ULL;
        uint32_t cur = u;
        RtU128 rem = k;
        while (!rem.is_zero()) {
            DagRopeLenKH lkh = ld_rope_lkh(cur);
            if (rem == lkh.len()) {
                DagRopeHash hs = ld_rope_hash(cur);
                acc1 = add_mod_p1(mul_mod_p1(acc1, hs.p1), hs.h1);
                break;
            }
            uint32_t l = ld_rope_a(cur);
            if (lkh.kind() == DAG_ROPE_RUN) {
                uint64_t g = 0ULL, p1 = 1ULL;
                rt_run_geom_and_pow_p1(rem.lo, g, p1);
                uint64_t rh1 = mul_mod_p1(static_cast<uint64_t>(l) + 1ULL, g);
                acc1 = add_mod_p1(mul_mod_p1(acc1, p1), rh1);
                break;
            }
            DagRopeLenKH lkhl = ld_rope_lkh(l);
            RtU128 ll = lkhl.len();
            if (rem <= ll) {
                if (lkh.height() >= DAG_LJUMP_MIN_HEIGHT && ljump_cache != nullptr) {
                    DagJumpNode jn{};
                    if (peek_ljump(cur, jn)) {
                        if (jn.levels >= 5u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[4]); if (rem <= tl.len()) { cur = jn.tgt[4]; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 4u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[3]); if (rem <= tl.len()) { cur = jn.tgt[3]; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 3u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[2]); if (rem <= tl.len()) { cur = jn.tgt[2]; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 2u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[1]); if (rem <= tl.len()) { cur = jn.tgt[1]; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                        if (jn.levels >= 1u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[0]); if (rem <= tl.len()) { cur = jn.tgt[0]; ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    }
                }
                cur = l;
            } else {
                DagRopeHash hsl = ld_rope_hash(l);
                acc1 = add_mod_p1(mul_mod_p1(acc1, hsl.p1), hsl.h1);
                rem = RtU128::sub(rem, ll);
                cur = ld_rope_b(cur);
            }
        }
        return acc1;
    }

    // -------------------------------------------------------------------------
    // 4. Deterministic Zero-Collision `slice_eq` & Iterative `cmp_stacks`
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static void eq_key(
        uint32_t u, RtU128 ou, uint32_t v, RtU128 ov,
        uint32_t& ox_u, RtU128& ox_ou, uint32_t& ox_v, RtU128& ox_ov
    ) {
        if (u < v || (u == v && ou <= ov)) {
            ox_u = u; ox_ou = ou; ox_v = v; ox_ov = ov;
        } else {
            ox_u = v; ox_ou = ov; ox_v = u; ox_ov = ou;
        }
    }

    __host__ __device__ __forceinline__ uint32_t eq_bucket(
        uint32_t u, RtU128 ou, uint32_t v, RtU128 ov, RtU128 len
    ) const {
        uint64_t h = (static_cast<uint64_t>(u) * 0x9e3779b97f4a7c15ULL) ^
                     (static_cast<uint64_t>(v) * 0xbf58476d1ce4e5b9ULL) ^
                     rotl64(ou.lo, 13u) ^ rotl64(ou.hi, 7u) ^
                     rotl64(ov.lo, 29u) ^ rotl64(ov.hi, 19u) ^
                     (len.lo * 0x94d049bb133111ebULL);
        h ^= h >> 31;
        h *= 0x94d049bb133111ebULL;
        return (static_cast<uint32_t>(h ^ (h >> 29)) & ~3u) & ctrl->eq_memo_mask;
    }

    __host__ __device__ __forceinline__ bool eq_memo_has(
        uint32_t u, RtU128 ou, uint32_t v, RtU128 ov, RtU128 len
    ) const {
        if (eq_memo == nullptr) return false;
        uint32_t x = 0u, y = 0u;
        RtU128 ox{}, oy{};
        eq_key(u, ou, v, ov, x, ox, y, oy);
        uint32_t base = eq_bucket(x, ox, y, oy, len);
        uint32_t ep = ctrl->rt_epoch;
        for (uint32_t way = 0u; way < 4u; ++way) {
            DagEqMemoSlot sl = ld_eq(base + way);
            if (sl.epoch == ep && sl.u == x && sl.v == y && sl.ou == ox && sl.ov == oy && sl.len == len) {
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void eq_memo_put(
        uint32_t u, RtU128 ou, uint32_t v, RtU128 ov, RtU128 len
    ) const {
        if (eq_memo == nullptr || (u == v && ou == ov)) return;
        uint32_t x = 0u, y = 0u;
        RtU128 ox{}, oy{};
        eq_key(u, ou, v, ov, x, ox, y, oy);
        uint32_t base = eq_bucket(x, ox, y, oy, len);
        uint32_t ep = ctrl->rt_epoch;
        for (uint32_t way = 0u; way < 4u; ++way) {
            DagEqMemoSlot sl = ld_eq(base + way);
            if (sl.epoch != ep || (sl.u == x && sl.v == y && sl.ou == ox && sl.ov == oy && sl.len == len)) {
                eq_memo[base + way] = DagEqMemoSlot{ep, x, y, 0u, ox, oy, len};
                return;
            }
        }
        uint32_t vic = (x ^ ((y << 5) | (y >> 27)) ^ static_cast<uint32_t>(ox.lo)) & 3u;
        eq_memo[base + vic] = DagEqMemoSlot{ep, x, y, 0u, ox, oy, len};
    }

    __host__ __device__ IN4IN_NOINLINE int32_t slice_eq(
        uint32_t u0, RtU128 ou0, uint32_t v0, RtU128 ov0, RtU128 l0, bool& out_eq
    ) const {
        if (l0.is_zero() || (u0 == v0 && ou0 == ov0)) { out_eq = true; return RT_ERR_OK; }
        RtSliceFrame* stk = scratch->eq_stk;
        uint32_t sp = 0u;
        stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u0, v0, 0u, ou0, ov0, l0};
        uint32_t steps = 0u;
        while (sp > 0u) {
            RtSliceFrame fr = ld_eqframe(--sp);
            if (fr.kind == RTSF_MARK_EQ) {
                if (fr.ou.is_zero() && fr.ov.is_zero() &&
                    fr.len == ld_rope_lkh(fr.u).len() &&
                    fr.len == ld_rope_lkh(fr.v).len()) {
                    union_canon(fr.u, fr.v);
                } else {
                    eq_memo_put(fr.u, fr.ou, fr.v, fr.ov, fr.len);
                }
                continue;
            }
            uint32_t u = fr.u, v = fr.v;
            RtU128 ou = fr.ou, ov = fr.ov, len = fr.len;
            if (len.is_zero()) continue;
            while (true) {
                DagRopeLenKH lkh = ld_rope_lkh(u);
                if (lkh.kind() != DAG_ROPE_CAT) break;
                uint32_t ua = ld_rope_a(u);
                RtU128 lul = ld_rope_lkh(ua).len();
                if (RtU128::add(ou, len) <= lul) {
                    u = ua;
                } else if (ou >= lul) {
                    ou = RtU128::sub(ou, lul);
                    u = ld_rope_b(u);
                } else break;
            }
            while (true) {
                DagRopeLenKH lkh = ld_rope_lkh(v);
                if (lkh.kind() != DAG_ROPE_CAT) break;
                uint32_t va = ld_rope_a(v);
                RtU128 lvl = ld_rope_lkh(va).len();
                if (RtU128::add(ov, len) <= lvl) {
                    v = va;
                } else if (ov >= lvl) {
                    ov = RtU128::sub(ov, lvl);
                    v = ld_rope_b(v);
                } else break;
            }
            if (u == v && ou == ov) continue;
            DagRopeLenKH lkhu = ld_rope_lkh(u);
            DagRopeLenKH lkhv = ld_rope_lkh(v);
            bool full_u = ou.is_zero() && (len == lkhu.len());
            bool full_v = ov.is_zero() && (len == lkhv.len());
            if (full_u) { uint32_t cu = find_canon(u); if (cu != u) { u = cu; lkhu = ld_rope_lkh(u); } }
            if (full_v) { uint32_t cv = find_canon(v); if (cv != v) { v = cv; lkhv = ld_rope_lkh(v); } }
            if (u == v && ou == ov) continue;
            uint8_t ku = lkhu.kind(), kv = lkhv.kind();
            if (ku == DAG_ROPE_RUN && kv == DAG_ROPE_RUN) {
                if (ld_rope_a(u) != ld_rope_a(v)) { out_eq = false; return RT_ERR_OK; }
                continue;
            }
            if (ku == DAG_ROPE_RUN || kv == DAG_ROPE_RUN) { out_eq = false; return RT_ERR_OK; }
            if (full_u && full_v && ld_rope_h1(u) != ld_rope_h1(v)) { out_eq = false; return RT_ERR_OK; }
            if (eq_memo_has(u, ou, v, ov, len)) continue;
            if (++steps > 131072u) return RT_ERR_BUDGET;
            if (sp + 3u > RT_EQ_STK_CAP) { ctrl->diag_stk_ovf += 1ULL; return RT_ERR_OVERFLOW; }
            uint32_t ul = ld_rope_a(u), ur = ld_rope_b(u), vl = ld_rope_a(v), vr = ld_rope_b(v);
            RtU128 lu = RtU128::sub(ld_rope_lkh(ul).len(), ou);
            RtU128 lv = RtU128::sub(ld_rope_lkh(vl).len(), ov);
            stk[sp++] = RtSliceFrame{RTSF_MARK_EQ, {0u, 0u, 0u}, u, v, 0u, ou, ov, len};
            if (lu == lv) {
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ur, vr, 0u, RtU128::zero(), RtU128::zero(), RtU128::sub(len, lu)};
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lu};
            } else if (lu < lv) {
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ur, v, 0u, RtU128::zero(), RtU128::add(ov, lu), RtU128::sub(len, lu)};
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lu};
            } else {
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u, vr, 0u, RtU128::add(ou, lv), RtU128::zero(), RtU128::sub(len, lv)};
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lv};
            }
        }
        out_eq = true;
        return RT_ERR_OK;
    }

    __host__ __device__ __forceinline__ int32_t rope_eq(uint32_t u, uint32_t v, bool& out_eq) const {
        uint32_t cu = find_canon(u);
        uint32_t cv = find_canon(v);
        if (cu == cv) { out_eq = true; return RT_ERR_OK; }
        DagRopeLenKH lkhu = ld_rope_lkh(cu);
        DagRopeLenKH lkhv = ld_rope_lkh(cv);
        if (lkhu.len() != lkhv.len()) { out_eq = false; return RT_ERR_OK; }
        DagRopeHead hdu = ld_rope_head(cu);
        DagRopeHead hdv = ld_rope_head(cv);
        if (hdu.first_sym != hdv.first_sym || hdu.first_cnt != hdv.first_cnt ||
            ld_rope_h1(cu) != ld_rope_h1(cv)) {
            out_eq = false;
            return RT_ERR_OK;
        }
        return slice_eq(cu, RtU128::zero(), cv, RtU128::zero(), lkhu.len(), out_eq);
    }

    // 100% Iterative Stackless `cmp_slices_iter` (ZERO recursion!)
    __host__ __device__ IN4IN_NOINLINE int32_t cmp_slices_iter(
        uint32_t u0, RtU128 ou0, uint32_t v0, RtU128 ov0, RtU128 l0, int8_t& out_ord
    ) const {
        if (l0.is_zero() || (u0 == v0 && ou0 == ov0)) { out_ord = GC_ORD_EQUAL; return RT_ERR_OK; }
        RtSliceFrame* stk = scratch->cmp_stk;
        uint32_t sp = 0u;
        stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u0, v0, 0u, ou0, ov0, l0};
        uint32_t steps = 0u;
        while (sp > 0u) {
            RtSliceFrame fr = ld_cmpframe(--sp);
            if (fr.kind == RTSF_MARK_EQ) {
                if (fr.ou.is_zero() && fr.ov.is_zero() &&
                    fr.len == ld_rope_lkh(fr.u).len() &&
                    fr.len == ld_rope_lkh(fr.v).len()) {
                    union_canon(fr.u, fr.v);
                } else {
                    eq_memo_put(fr.u, fr.ou, fr.v, fr.ov, fr.len);
                }
                continue;
            }
            uint32_t u = fr.u, v = fr.v;
            RtU128 ou = fr.ou, ov = fr.ov, len = fr.len;
            if (len.is_zero() || (u == v && ou == ov)) continue;
            while (true) {
                DagRopeLenKH lkh = ld_rope_lkh(u);
                if (lkh.kind() != DAG_ROPE_CAT) break;
                uint32_t ua = ld_rope_a(u);
                RtU128 lul = ld_rope_lkh(ua).len();
                if (RtU128::add(ou, len) <= lul) {
                    u = ua;
                } else if (ou >= lul) {
                    ou = RtU128::sub(ou, lul);
                    u = ld_rope_b(u);
                } else break;
            }
            while (true) {
                DagRopeLenKH lkh = ld_rope_lkh(v);
                if (lkh.kind() != DAG_ROPE_CAT) break;
                uint32_t va = ld_rope_a(v);
                RtU128 lvl = ld_rope_lkh(va).len();
                if (RtU128::add(ov, len) <= lvl) {
                    v = va;
                } else if (ov >= lvl) {
                    ov = RtU128::sub(ov, lvl);
                    v = ld_rope_b(v);
                } else break;
            }
            if (u == v && ou == ov) continue;
            DagRopeLenKH lkhu = ld_rope_lkh(u);
            DagRopeLenKH lkhv = ld_rope_lkh(v);
            if (ou.is_zero() && len == lkhu.len()) {
                uint32_t cu = find_canon(u);
                if (cu != u) { u = cu; lkhu = ld_rope_lkh(u); }
            }
            if (ov.is_zero() && len == lkhv.len()) {
                uint32_t cv = find_canon(v);
                if (cv != v) { v = cv; lkhv = ld_rope_lkh(v); }
            }
            if (u == v && ou == ov) continue;
            DagRopeHead hdu = ld_rope_head(u);
            DagRopeHead hdv = ld_rope_head(v);
            if (ou.is_zero() && ov.is_zero() && hdu.first_sym != hdv.first_sym) {
                out_ord = gc_cmp_u32(hdv.first_sym, hdu.first_sym);
                return RT_ERR_OK;
            }
            uint8_t ku = lkhu.kind(), kv = lkhv.kind();
            if (ku == DAG_ROPE_RUN && kv == DAG_ROPE_RUN) {
                if (hdu.a != hdv.a) {
                    out_ord = gc_cmp_u32(hdv.a, hdu.a);
                    return RT_ERR_OK;
                }
                continue;
            }
            if ((ku == DAG_ROPE_CAT || kv == DAG_ROPE_CAT) && eq_memo_has(u, ou, v, ov, len)) {
                continue;
            }
            if (++steps > 131072u) return RT_ERR_BUDGET;
            if (sp + 3u > RT_CMP_STK_CAP) { ctrl->diag_stk_ovf += 1ULL; return RT_ERR_OVERFLOW; }
            if (ku == DAG_ROPE_CAT && kv == DAG_ROPE_CAT) {
                uint32_t ul = hdu.a, ur = ld_rope_b(u), vl = hdv.a, vr = ld_rope_b(v);
                RtU128 lu = RtU128::sub(ld_rope_lkh(ul).len(), ou);
                RtU128 lv = RtU128::sub(ld_rope_lkh(vl).len(), ov);
                stk[sp++] = RtSliceFrame{RTSF_MARK_EQ, {0u, 0u, 0u}, u, v, 0u, ou, ov, len};
                if (lu == lv) {
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ur, vr, 0u, RtU128::zero(), RtU128::zero(), RtU128::sub(len, lu)};
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lu};
                } else if (lu < lv) {
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ur, v, 0u, RtU128::zero(), RtU128::add(ov, lu), RtU128::sub(len, lu)};
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lu};
                } else {
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u, vr, 0u, RtU128::add(ou, lv), RtU128::zero(), RtU128::sub(len, lv)};
                    stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, vl, 0u, ou, ov, lv};
                }
            } else if (ku == DAG_ROPE_CAT) {
                uint32_t ul = hdu.a;
                RtU128 lu = RtU128::sub(ld_rope_lkh(ul).len(), ou);
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ld_rope_b(u), v, 0u, RtU128::zero(), RtU128::add(ov, lu), RtU128::sub(len, lu)};
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, ul, v, 0u, ou, ov, lu};
            } else {
                uint32_t vl = hdv.a;
                RtU128 lv = RtU128::sub(ld_rope_lkh(vl).len(), ov);
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u, ld_rope_b(v), 0u, RtU128::add(ou, lv), RtU128::zero(), RtU128::sub(len, lv)};
                stk[sp++] = RtSliceFrame{RTSF_CHECK, {0u, 0u, 0u}, u, vl, 0u, ou, ov, lv};
            }
        }
        out_ord = GC_ORD_EQUAL;
        return RT_ERR_OK;
    }

    // Exact `ValidStack` comparator (`[1, 0] < [0] < [0, 0]`), 100% deterministic!
    __host__ __device__ IN4IN_NOINLINE int32_t cmp_stacks(uint32_t u, uint32_t v, int8_t& out_ord) const {
        u = find_canon(u);
        v = find_canon(v);
        if (u == v) { out_ord = GC_ORD_EQUAL; return RT_ERR_OK; }
        if (u == DAG_RID_EMPTY) { out_ord = GC_ORD_LESS; return RT_ERR_OK; }
        if (v == DAG_RID_EMPTY) { out_ord = GC_ORD_GREATER; return RT_ERR_OK; }
        DagRopeHead hdu = ld_rope_head(u);
        DagRopeHead hdv = ld_rope_head(v);
        if (hdu.first_sym != hdv.first_sym) {
            out_ord = gc_cmp_u32(hdv.first_sym, hdu.first_sym);
            return RT_ERR_OK;
        }
        RtU128 lu = ld_rope_lkh(u).len();
        RtU128 lv = ld_rope_lkh(v).len();
        if (lu == lv && hdu.first_cnt == hdv.first_cnt && ld_rope_h1(u) == ld_rope_h1(v)) {
            bool eq = false;
            int32_t err = slice_eq(u, RtU128::zero(), v, RtU128::zero(), lu, eq);
            if (err != RT_ERR_OK) return err;
            if (eq) { out_ord = GC_ORD_EQUAL; return RT_ERR_OK; }
        }
        if (hdu.first_cnt != hdv.first_cnt) {
            uint64_t l64 = (hdu.first_cnt < hdv.first_cnt) ? hdu.first_cnt : hdv.first_cnt;
            RtU128 l = RtU128::from_u64(l64);
            uint32_t su = char_at(u, l);
            uint32_t sv = char_at(v, l);
            if (su == DAG_SYM_INF) { out_ord = GC_ORD_LESS; return RT_ERR_OK; }
            if (sv == DAG_SYM_INF) { out_ord = GC_ORD_GREATER; return RT_ERR_OK; }
            out_ord = gc_cmp_u32(sv, su);
            return RT_ERR_OK;
        }
        RtU128 min_l = (lu < lv) ? lu : lv;
        int8_t o = GC_ORD_EQUAL;
        int32_t err = cmp_slices_iter(u, RtU128::zero(), v, RtU128::zero(), min_l, o);
        if (err != RT_ERR_OK) return err;
        if (o != GC_ORD_EQUAL) { out_ord = o; return RT_ERR_OK; }
        out_ord = RtU128::cmp(lu, lv);
        return RT_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // 5. Direct `ZeroEval` Cache & Direct-Indexed `RangeTable` (`rt_heads`/`rt_recs`)
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static uint32_t wid_slot(int32_t wid) {
        return (rw_abs_u32(wid) << 1) | ((wid < 0) ? 1u : 0u);
    }

    __host__ __device__ __forceinline__ uint32_t zero_memo_bucket(int32_t w) const {
        uint64_t x = static_cast<uint64_t>(static_cast<uint32_t>(w)) * 0x9e3779b97f4a7c15ULL;
        x ^= x >> 31;
        x *= 0x94d049bb133111ebULL;
        return (static_cast<uint32_t>(x ^ (x >> 29)) & ~3u) & ctrl->zero_eval_mask;
    }

    __host__ __device__ __forceinline__ bool zero_memo_get(int32_t w, uint32_t& out_rid) const {
        if (zero_eval_memo == nullptr) return false;
        uint32_t base = zero_memo_bucket(w);
        uint32_t ep = ctrl->rt_epoch;
        for (uint32_t way = 0u; way < 4u; ++way) {
            ZeroEvalSlot sl = ld_zmemo(base + way);
            if (sl.epoch == ep && sl.w == w) {
                out_rid = sl.out_rid;
                return true;
            }
        }
        return false;
    }

    __host__ __device__ __forceinline__ void zero_memo_put(int32_t w, uint32_t out_rid) const {
        if (zero_eval_memo == nullptr || w == RW_ID || w == RW_UNKNOWN || out_rid == DAG_RID_EMPTY) return;
        ctrl->has_zero_memo = 1u;
        uint32_t base = zero_memo_bucket(w);
        uint32_t ep = ctrl->rt_epoch;
        for (uint32_t way = 0u; way < 4u; ++way) {
            ZeroEvalSlot sl = ld_zmemo(base + way);
            if (sl.epoch != ep || sl.w == w) {
                zero_eval_memo[base + way] = ZeroEvalSlot{ep, w, out_rid, 0u};
                return;
            }
        }
        uint32_t vic = static_cast<uint32_t>(w) & 3u;
        zero_eval_memo[base + vic] = ZeroEvalSlot{ep, w, out_rid, 0u};
    }

    __host__ __device__ __forceinline__ static uint32_t rt_rec_sym_mask(
        uint32_t p, uint32_t p_first, uint32_t lo, uint32_t hi
    ) {
        if (p == DAG_RID_EMPTY) {
            if (lo > hi) return 0u;
            uint32_t lc = (lo < 31u) ? lo : 31u;
            uint32_t hc = (hi < 31u) ? hi : 31u;
            return ((~0u) >> (31u - (hc - lc))) << lc;
        }
        uint32_t sc = (p_first < 31u) ? p_first : 31u;
        return 1u << sc;
    }

    // Fast out-of-line left-run replacement (no `ld_rope_lkh(l).len()` loads along spine!)
    __host__ __device__ IN4IN_NOINLINE int32_t replace_left_run(
        uint32_t x, uint32_t q, uint32_t& out_id
    ) const {
        uint32_t* sbuf = get_spine_buf();
        uint32_t cur = x;
        uint32_t slen = 0u;
        while (ld_rope_lkh(cur).kind() == DAG_ROPE_CAT) {
            if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
            sbuf[slen++] = ld_rope_b(cur);
            cur = ld_rope_a(cur);
        }
        return splice_head_and_spine(q, DAG_RID_EMPTY, slen, out_id);
    }

    // Out-of-line deep `!p_is_run` matcher (keeps `rt_lookup` I-cache footprint SMALLER than v0.9!):
    // Touches ZERO Sector-1 (`DagRopeSlot::b`) spine lines and ZERO `sbuf` writes on reject, uses
    // `ljump` binary-lifting directly on `height >= DAG_LJUMP_MIN_HEIGHT`, and calls `replace_prefix`
    // ONLY after a match is confirmed!
    __host__ __device__ IN4IN_NOINLINE int32_t match_cat_deep(
        uint32_t x, DagRopeLenKH lkh_x, RtU128 xlen, RtRecSlot rec, RtU128 plen,
        bool& out_matched, uint32_t& out_rid
    ) const {
        out_matched = false;
        uint32_t cur = x;
        uint32_t prev = DAG_RID_EMPTY;
        DagRopeLenKH cur_lkh = lkh_x;
        RtU128 cur_len = xlen;
        while (cur_len > plen && cur_lkh.kind() == DAG_ROPE_CAT) {
            if (cur_lkh.height() >= DAG_LJUMP_MIN_HEIGHT && ljump_cache != nullptr) {
                DagJumpNode jn{};
                if (get_or_build_ljump(cur, jn)) {
                    if (jn.levels >= 5u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[4]); if (tl.len() > plen) { cur = jn.tgt[4]; cur_lkh = tl; cur_len = tl.len(); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 4u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[3]); if (tl.len() > plen) { cur = jn.tgt[3]; cur_lkh = tl; cur_len = tl.len(); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 3u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[2]); if (tl.len() > plen) { cur = jn.tgt[2]; cur_lkh = tl; cur_len = tl.len(); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 2u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[1]); if (tl.len() > plen) { cur = jn.tgt[1]; cur_lkh = tl; cur_len = tl.len(); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                    if (jn.levels >= 1u) { DagRopeLenKH tl = ld_rope_lkh(jn.tgt[0]); if (tl.len() > plen) { cur = jn.tgt[0]; cur_lkh = tl; cur_len = tl.len(); ctrl->diag_dag_ljumps += 1ULL; continue; } }
                }
            }
            uint32_t l = ld_rope_a(cur);
            DagRopeLenKH llkh = ld_rope_lkh(l);
            RtU128 ll = llkh.len();
            if (ll < plen) break;
            prev = cur;
            cur = l;
            cur_lkh = llkh;
            cur_len = ll;
        }
        bool matched = false;
        if (cur_len == plen) {
            bool nxt_ok = (rec.lo == 0u && rec.hi == DAG_SYM_INF);
            if (!nxt_ok) {
                uint32_t nxt = ld_rope_first_sym(ld_rope_b(prev));
                nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
            }
            if (nxt_ok) {
                uint32_t c_cur = find_canon(cur);
                uint32_t c_p   = find_canon(rec.p);
                bool eq = (c_cur == c_p);
                if (!eq && ld_rope_h1(c_cur) == ld_rope_h1(rec.p)) {
                    int32_t err = slice_eq(c_cur, RtU128::zero(), c_p, RtU128::zero(), plen, eq);
                    if (err != RT_ERR_OK) return err;
                }
                matched = eq;
            }
        } else {
            bool nxt_ok = true;
            if (!(rec.lo == 0u && rec.hi == DAG_SYM_INF)) {
                uint32_t nxt = char_at_fast(cur, plen);
                nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
            }
            if (nxt_ok && prefix_hash(cur, plen) == ld_rope_h1(rec.p)) {
                uint32_t c_p = find_canon(rec.p);
                bool eq = false;
                int32_t err = slice_eq(cur, RtU128::zero(), c_p, RtU128::zero(), plen, eq);
                if (err != RT_ERR_OK) return err;
                matched = eq;
            }
        }
        if (matched) {
            uint32_t* sbuf = get_spine_buf();
            uint32_t sc = x;
            uint32_t slen = 0u;
            while (sc != cur) {
                if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                sbuf[slen++] = ld_rope_b(sc);
                sc = ld_rope_a(sc);
            }
            uint32_t cur_rem = DAG_RID_EMPTY;
            if (cur_len != plen) {
                int32_t err = drop_prefix(cur, plen, cur_rem);
                if (err != RT_ERR_OK) return err;
            }
            int32_t err = splice_head_and_spine(rec.q, cur_rem, slen, out_rid);
            if (err != RT_ERR_OK) return err;
            out_matched = true;
        }
        return RT_ERR_OK;
    }

    // Sprint 62F (61F upgrade): Inline 1-load `RtHeadSlot` pre-filters eliminate ABI `CALL`
    // overhead on EVERY epoch-miss and `sym_mask` / bit-32 fast-reject inside `eval_at`!
    __host__ __device__ __forceinline__ bool rt_head_probe_zero(
        int32_t wid, uint32_t& out_head, uint64_t& loc_fast_rejects
    ) const {
        uint32_t slot = wid_slot(wid);
        if (slot >= ctrl->rt_heads_cap) return false;
        RtHeadSlot hd = ld_rthead(slot);
        if (hd.epoch() != ctrl->rt_table_epoch) return false;
        if ((hd.raw & (1ULL << 32)) == 0ULL) {
            loc_fast_rejects += 1ULL;
            return false;
        }
        out_head = hd.head();
        return out_head != RT_HEAD_EMPTY20;
    }

    __host__ __device__ __forceinline__ bool rt_head_probe_sym(
        int32_t wid, uint32_t xf_hint, uint32_t& out_head, uint64_t& loc_fast_rejects
    ) const {
        uint32_t slot = wid_slot(wid);
        if (slot >= ctrl->rt_heads_cap) return false;
        RtHeadSlot hd = ld_rthead(slot);
        if (hd.epoch() != ctrl->rt_table_epoch) return false;
        uint32_t sbit = (xf_hint < 31u) ? xf_hint : 31u;
        if ((hd.sym_mask() & (1u << sbit)) == 0u) {
            loc_fast_rejects += 1ULL;
            return false;
        }
        out_head = hd.head();
        return out_head != RT_HEAD_EMPTY20;
    }

    // Dedicated zero-`ropes`-load lookup for `x == DAG_RID_ZERO` (`[0]`) (`61F` `rt_lookup_zero`)!
    // Compact 2-arg ABI: returns 1 on hit, 0 on miss, < 0 on error (zero `&bool` / `&fast_rej` stack params!).
    __host__ __device__ IN4IN_NOINLINE int32_t rt_lookup_zero_chain(
        uint32_t idx, uint32_t& out_rid
    ) const {
        uint64_t frej = 0ULL;
        while (idx != RT_HEAD_EMPTY20) {
            RtRecSlot rec = ld_rtrec(idx);
            if (rec.p == DAG_RID_EMPTY) {
                if (rec.lo == 0u) {
                    uint32_t out = DAG_RID_ZERO;
                    if (rec.q != DAG_RID_EMPTY) {
                        int32_t err = concat(rec.q, DAG_RID_ZERO, out);
                        if (err != RT_ERR_OK) {
                            if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                            return err;
                        }
                    }
                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                    out_rid = out;
                    return 1;
                }
            } else if (rec.p == DAG_RID_ZERO) {
                if (rec.hi == DAG_SYM_INF) {
                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                    out_rid = rec.q;
                    return 1;
                }
            } else {
                frej += 1ULL;
            }
            idx = rec.next;
        }
        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
        return 0;
    }

    // Out-of-line Sprint 61F deep `RangeTable_DAG` matcher (`x_h >= RT_HYBRID_MIN_H`) with:
    //   1. Unconstrained `rec.lo == 0 && rec.hi == DAG_SYM_INF` bypass (zero `find_run_nxt_sector0`!),
    //   2. 1-cycle register `run_nxt` + 20-cycle `__shared__` `ctrl->last_run_x` cache,
    //   3. Sector-0-first `ljump`-accelerated `find_run_nxt_sector0` + `match_cat_deep`.
    // Returns 1 on hit, 0 on miss, < 0 on error.
    __host__ __device__ IN4IN_NOINLINE int32_t rt_lookup_deep_60f(
        uint32_t idx, uint32_t x, uint32_t xf, DagRopeLenKH lkh_x, RtU128 xlen,
        uint64_t xfc, uint8_t x_kind, uint32_t x_a,
        uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        bool has_run_nxt = false;
        uint32_t run_nxt = DAG_SYM_INF;
        uint64_t frej = 0ULL;
        while (idx != RT_HEAD_EMPTY20) {
            RtRecSlot rec = ld_rtrec(idx);
            if (rec.p == DAG_RID_EMPTY) {
                if (xf >= rec.lo && xf <= rec.hi) {
                    uint32_t out = x;
                    if (rec.q != DAG_RID_EMPTY) {
                        int32_t err = concat(rec.q, x, out);
                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                    }
                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                    out_rid = out;
                    out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                    return 1;
                }
            } else if (rec.p_first == xf) {
                if (rec.p_len32 != 0xFFFFFFFFu && xlen.hi == 0ULL && xlen.lo < static_cast<uint64_t>(rec.p_len32)) {
                    frej += 1ULL;
                    idx = rec.next; continue;
                }
                bool p_is_run = (rec.p_fc_kind & 0x80000000u) != 0u;
                uint32_t p_fc31 = rec.p_fc_kind & 0x7FFFFFFFu;
                if (!p_is_run && x_kind == DAG_ROPE_RUN) {
                    frej += 1ULL;
                    idx = rec.next; continue;
                }
                if (p_fc31 != 0x7FFFFFFFu) {
                    if (p_is_run) {
                        if (xfc < static_cast<uint64_t>(p_fc31)) {
                            frej += 1ULL;
                            idx = rec.next; continue;
                        }
                    } else if (xfc != static_cast<uint64_t>(p_fc31)) {
                        frej += 1ULL;
                        idx = rec.next; continue;
                    }
                }
                if (p_is_run) {
                    RtU128 plen = (rec.p_len32 != 0xFFFFFFFFu)
                        ? RtU128::from_u64(static_cast<uint64_t>(rec.p_len32))
                        : ld_rope_lkh(rec.p).len();
                    uint64_t p_fc = (p_fc31 != 0x7FFFFFFFu) ? static_cast<uint64_t>(p_fc31) : plen.lo;
                    if (xlen >= plen && xfc >= p_fc) {
                        if (xlen == plen) {
                            if (rec.hi == DAG_SYM_INF) {
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = rec.q;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else if (xfc > p_fc) {
                            if (xf >= rec.lo && xf <= rec.hi) {
                                uint32_t out = 0u;
                                int32_t err = (rec.q == DAG_RID_EMPTY && plen.hi == 0ULL && plen.lo <= 9223372036854775807ULL)
                                    ? shift_first_cnt(x, -static_cast<int64_t>(plen.lo), out)
                                    : replace_prefix(x, plen, rec.q, out);
                                if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else if (x_kind == DAG_ROPE_CAT && x_a == rec.p) {
                            uint32_t xs = ld_rope_b(x);
                            bool nxt_ok = (rec.lo == 0u && rec.hi == DAG_SYM_INF);
                            if (!nxt_ok) {
                                uint32_t nxt = ld_rope_first_sym(xs);
                                nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
                            }
                            if (nxt_ok) {
                                uint32_t out = xs;
                                if (rec.q != DAG_RID_EMPTY) {
                                    int32_t err = concat(rec.q, xs, out);
                                    if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else if (rec.lo == 0u && rec.hi == DAG_SYM_INF) {
                            uint32_t out = 0u;
                            int32_t err = (rec.q == DAG_RID_EMPTY)
                                ? drop_left_run(x, out)
                                : replace_left_run(x, rec.q, out);
                            if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                            if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                            out_rid = out;
                            out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                            return 1;
                        } else {
                            if (!has_run_nxt) {
                                if (ctrl->last_run_x == x) {
                                    run_nxt = ctrl->last_run_nxt;
                                } else {
                                    run_nxt = find_run_nxt_sector0(x, lkh_x);
                                    ctrl->last_run_x = x;
                                    ctrl->last_run_nxt = run_nxt;
                                }
                                has_run_nxt = true;
                            }
                            if (run_nxt >= rec.lo && run_nxt <= rec.hi) {
                                uint32_t out = 0u;
                                int32_t err = (rec.q == DAG_RID_EMPTY)
                                    ? drop_left_run(x, out)
                                    : replace_left_run(x, rec.q, out);
                                if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        }
                    }
                } else {
                    RtU128 plen = (rec.p_len32 != 0xFFFFFFFFu)
                        ? RtU128::from_u64(static_cast<uint64_t>(rec.p_len32))
                        : ld_rope_lkh(rec.p).len();
                    bool fc_ok = (p_fc31 != 0x7FFFFFFFu) || (xfc == ld_rope_head(rec.p).first_cnt);
                    if (fc_ok && xlen >= plen) {
                        if (xlen == plen) {
                            if (rec.hi == DAG_SYM_INF) {
                                uint32_t cp = find_canon(rec.p);
                                bool eq = (x == cp);
                                if (!eq && ld_rope_h1(x) == ld_rope_h1(rec.p)) {
                                    int32_t err = slice_eq(x, RtU128::zero(), cp, RtU128::zero(), plen, eq);
                                    if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                }
                                if (eq) {
                                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                    out_rid = rec.q;
                                    out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                    return 1;
                                }
                            }
                        } else {
                            bool matched = false;
                            uint32_t out = 0u;
                            int32_t err = match_cat_deep(x, lkh_x, xlen, rec, plen, matched, out);
                            if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                            if (matched) {
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        }
                    }
                }
            }
            idx = rec.next;
        }
        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
        return 0;
    }

    // Razor-sharp shallow `RangeTable_DAG` lookup (`x != DAG_RID_ZERO`)!
    // Reuses `xfc_in` & `xa_in` already loaded by `eval_at` (ZERO duplicate `ld_rope_head(x)`!)
    // + unconstrained `(rec.lo == 0 && rec.hi == INF)` fast bypasses (`63F` v0.8.9 port!).
    // Returns 1 on hit, 0 on miss, < 0 on error. Dispatches deep ropes (`x_h >= RT_HYBRID_MIN_H`)
    // immediately out-of-line to `rt_lookup_deep_60f`!
    __host__ __device__ IN4IN_NOINLINE int32_t rt_lookup_shallow(
        uint32_t idx, uint32_t x, uint32_t xf, uint64_t xfc, uint32_t x_a,
        uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        uint32_t orig_x = x;
        if (ctrl->has_canon_unions != 0u) {
            x = find_canon(x);
        }
        bool have_x_meta = false;
        DagRopeLenKH lkh_x{};
        RtU128 xlen = RtU128::zero();
        uint8_t x_kind = DAG_ROPE_RUN;
        uint32_t run_slen = 0u;
        bool has_run_nxt = false;
        uint32_t run_nxt = DAG_SYM_INF;
        uint64_t frej = 0ULL;

        while (idx != RT_HEAD_EMPTY20) {
            RtRecSlot rec = ld_rtrec(idx);
            if (rec.p == DAG_RID_EMPTY) {
                if ((rec.lo == 0u && rec.hi == DAG_SYM_INF) || (xf >= rec.lo && xf <= rec.hi)) {
                    uint32_t out = x;
                    if (rec.q != DAG_RID_EMPTY) {
                        int32_t err = concat(rec.q, x, out);
                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                    }
                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                    out_rid = out;
                    out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                    return 1;
                }
            } else if (rec.p_first == xf) {
                if (!have_x_meta) {
                    lkh_x  = ld_rope_lkh(x);
                    xlen   = lkh_x.len();
                    x_kind = lkh_x.kind();
                    if (x != orig_x) x_a = ld_rope_a(x);
                    if (lkh_x.height() >= RT_HYBRID_MIN_H) {
                        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                        return rt_lookup_deep_60f(idx, x, xf, lkh_x, xlen, xfc, x_kind, x_a, out_rid, out_rec);
                    }
                    have_x_meta = true;
                }
                if (rec.p_len32 != 0xFFFFFFFFu && xlen.hi == 0ULL && xlen.lo < static_cast<uint64_t>(rec.p_len32)) {
                    frej += 1ULL;
                    idx = rec.next; continue;
                }
                bool p_is_run = (rec.p_fc_kind & 0x80000000u) != 0u;
                uint32_t p_fc31 = rec.p_fc_kind & 0x7FFFFFFFu;
                if (!p_is_run && x_kind == DAG_ROPE_RUN) {
                    frej += 1ULL;
                    idx = rec.next; continue;
                }
                if (p_fc31 != 0x7FFFFFFFu) {
                    if (p_is_run) {
                        if (xfc < static_cast<uint64_t>(p_fc31)) {
                            frej += 1ULL;
                            idx = rec.next; continue;
                        }
                    } else if (xfc != static_cast<uint64_t>(p_fc31)) {
                        frej += 1ULL;
                        idx = rec.next; continue;
                    }
                }
                if (p_is_run) {
                    RtU128 plen = (rec.p_len32 != 0xFFFFFFFFu)
                        ? RtU128::from_u64(static_cast<uint64_t>(rec.p_len32))
                        : ld_rope_lkh(rec.p).len();
                    uint64_t p_fc = (p_fc31 != 0x7FFFFFFFu) ? static_cast<uint64_t>(p_fc31) : plen.lo;
                    if (xlen >= plen && xfc >= p_fc) {
                        if (xlen == plen) {
                            if (rec.hi == DAG_SYM_INF) {
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = rec.q;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else if (xfc > p_fc) {
                            if ((rec.lo == 0u && rec.hi == DAG_SYM_INF) || (xf >= rec.lo && xf <= rec.hi)) {
                                uint32_t out = 0u;
                                int32_t err = (rec.q == DAG_RID_EMPTY && plen.hi == 0ULL && plen.lo <= 9223372036854775807ULL)
                                    ? shift_first_cnt(x, -static_cast<int64_t>(plen.lo), out)
                                    : replace_prefix(x, plen, rec.q, out);
                                if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else if (x_kind == DAG_ROPE_CAT && x_a == rec.p) {
                            uint32_t xs = ld_rope_b(x);
                            bool nxt_ok = (rec.lo == 0u && rec.hi == DAG_SYM_INF);
                            if (!nxt_ok) {
                                uint32_t nxt = ld_rope_first_sym(xs);
                                nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
                            }
                            if (nxt_ok) {
                                uint32_t out = xs;
                                if (rec.q != DAG_RID_EMPTY) {
                                    int32_t err = concat(rec.q, xs, out);
                                    if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        } else {
                            if (run_slen == 0u) {
                                uint32_t* sbuf = get_spine_buf();
                                uint32_t cur = x;
                                uint32_t slen = 0u;
                                while (ld_rope_lkh(cur).kind() == DAG_ROPE_CAT) {
                                    if (slen >= RT_SPINE_CAP) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return RT_ERR_OVERFLOW; }
                                    sbuf[slen++] = ld_rope_b(cur);
                                    cur = ld_rope_a(cur);
                                }
                                run_slen = slen;
                                has_run_nxt = false;
                            }
                            bool nxt_ok = (rec.lo == 0u && rec.hi == DAG_SYM_INF);
                            if (!nxt_ok) {
                                if (!has_run_nxt) {
                                    uint32_t* sbuf = get_spine_buf();
                                    run_nxt = ld_rope_first_sym(ld_buf_u32(&sbuf[run_slen - 1u]));
                                    has_run_nxt = true;
                                }
                                nxt_ok = (run_nxt >= rec.lo && run_nxt <= rec.hi);
                            }
                            if (nxt_ok) {
                                uint32_t out = 0u;
                                int32_t err = splice_head_and_spine(rec.q, DAG_RID_EMPTY, run_slen, out);
                                if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                out_rid = out;
                                out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                return 1;
                            }
                        }
                    }
                } else {
                    RtU128 plen = (rec.p_len32 != 0xFFFFFFFFu)
                        ? RtU128::from_u64(static_cast<uint64_t>(rec.p_len32))
                        : ld_rope_lkh(rec.p).len();
                    bool fc_ok = (p_fc31 != 0x7FFFFFFFu) || (xfc == ld_rope_head(rec.p).first_cnt);
                    if (fc_ok && xlen >= plen) {
                        if (xlen == plen) {
                            if (rec.hi == DAG_SYM_INF) {
                                uint32_t cp = find_canon(rec.p);
                                bool eq = (x == cp);
                                if (!eq && ld_rope_h1(x) == ld_rope_h1(rec.p)) {
                                    int32_t err = slice_eq(x, RtU128::zero(), cp, RtU128::zero(), plen, eq);
                                    if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                }
                                if (eq) {
                                    if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                    out_rid = rec.q;
                                    out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                    return 1;
                                }
                            }
                        } else {
                            run_slen = 0u;
                            has_run_nxt = false;
                            uint32_t* sbuf = get_spine_buf();
                            uint32_t cur = x;
                            uint32_t slen = 0u;
                            DagRopeLenKH cur_lkh = lkh_x;
                            RtU128 cur_len = xlen;
                            while (cur_len > plen) {
                                if (cur_lkh.kind() != DAG_ROPE_CAT) break;
                                uint32_t l = ld_rope_a(cur);
                                DagRopeLenKH llkh = ld_rope_lkh(l);
                                RtU128 ll = llkh.len();
                                if (ll < plen) break;
                                if (slen >= RT_SPINE_CAP) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return RT_ERR_OVERFLOW; }
                                sbuf[slen++] = ld_rope_b(cur);
                                cur = l;
                                cur_lkh = llkh;
                                cur_len = ll;
                            }
                            if (cur_len == plen) {
                                bool nxt_ok = (rec.lo == 0u && rec.hi == DAG_SYM_INF);
                                if (!nxt_ok) {
                                    uint32_t nxt = ld_rope_first_sym(ld_buf_u32(&sbuf[slen - 1u]));
                                    nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
                                }
                                if (nxt_ok) {
                                    uint32_t c_cur = find_canon(cur);
                                    uint32_t c_p   = find_canon(rec.p);
                                    bool eq = (c_cur == c_p);
                                    if (!eq && ld_rope_h1(c_cur) == ld_rope_h1(rec.p)) {
                                        int32_t err = slice_eq(c_cur, RtU128::zero(), c_p, RtU128::zero(), plen, eq);
                                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                    }
                                    if (eq) {
                                        uint32_t out = 0u;
                                        int32_t err = splice_head_and_spine(rec.q, DAG_RID_EMPTY, slen, out);
                                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                        out_rid = out;
                                        out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                        return 1;
                                    }
                                }
                            } else {
                                bool nxt_ok = true;
                                if (!(rec.lo == 0u && rec.hi == DAG_SYM_INF)) {
                                    uint32_t nxt = char_at_fast(cur, plen);
                                    nxt_ok = (nxt >= rec.lo && nxt <= rec.hi);
                                }
                                if (nxt_ok && prefix_hash(cur, plen) == ld_rope_h1(rec.p)) {
                                    uint32_t c_p = find_canon(rec.p);
                                    bool eq = false;
                                    int32_t err = slice_eq(cur, RtU128::zero(), c_p, RtU128::zero(), plen, eq);
                                    if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                    if (eq) {
                                        uint32_t cur_rem = 0u, out = 0u;
                                        err = drop_prefix(cur, plen, cur_rem);
                                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                        err = splice_head_and_spine(rec.q, cur_rem, slen, out);
                                        if (err != RT_ERR_OK) { if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej; return err; }
                                        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
                                        out_rid = out;
                                        out_rec = RtRecVal{rec.p, rec.q, rec.lo, rec.hi};
                                        return 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
            idx = rec.next;
        }
        if (frej != 0ULL) ctrl->diag_rt_fast_rejects += frej;
        return 0;
    }

    // Compatibility wrapper for direct external/unit-test callers (e.g., E6b microbench)
    __host__ __device__ __forceinline__ int32_t rt_lookup(
        int32_t wid, uint32_t x, uint32_t xf_hint, bool& out_hit, uint32_t& out_rid,
        RtRecVal& out_rec, uint64_t& loc_fast_rejects
    ) const {
        out_hit = false;
        uint32_t hd = RT_HEAD_EMPTY20;
        if (!rt_head_probe_sym(wid, xf_hint, hd, loc_fast_rejects)) return RT_ERR_OK;
        DagRopeHead hdx = ld_rope_head(x);
        int32_t r = rt_lookup_shallow(hd, x, xf_hint, hdx.first_cnt, hdx.a, out_rid, out_rec);
        if (r < 0) return r;
        out_hit = (r > 0);
        return RT_ERR_OK;
    }

    __host__ __device__ IN4IN_NOINLINE int32_t rt_insert(int32_t wid, RtRecVal rec) const {
        uint32_t slot = wid_slot(wid);
        if (slot >= ctrl->rt_heads_cap) return RT_ERR_OK;
        rec.p = find_canon(rec.p);
        rec.q = find_canon(rec.q);
        uint32_t p_first = DAG_SYM_INF;
        uint32_t p_len32 = 0u;
        uint32_t p_fc_kind = 0u;
        if (rec.p != DAG_RID_EMPTY) {
            DagRopeLenKH plkh = ld_rope_lkh(rec.p);
            DagRopeHead  phd  = ld_rope_head(rec.p);
            p_first = phd.first_sym;
            RtU128 plen = plkh.len();
            p_len32 = (plen.hi == 0ULL && plen.lo < 0xFFFFFFFFULL)
                ? static_cast<uint32_t>(plen.lo) : 0xFFFFFFFFu;
            uint32_t fc31 = (phd.first_cnt < 0x7FFFFFFFULL)
                ? static_cast<uint32_t>(phd.first_cnt) : 0x7FFFFFFFu;
            p_fc_kind = ((plkh.kind() == DAG_ROPE_RUN) ? 0x80000000u : 0u) | fc31;
        }
        uint32_t rec_mask = rt_rec_sym_mask(rec.p, p_first, rec.lo, rec.hi);
        RtHeadSlot hd = ld_rthead(slot);
        uint32_t tep = ctrl->rt_table_epoch;
        uint32_t old_head = (hd.epoch() == tep) ? hd.head() : RT_HEAD_EMPTY20;
        uint32_t old_mask = (hd.epoch() == tep) ? hd.sym_mask() : 0u;

        // 63B/63C On-GPU Online Miss & Width Conservation Telemetry (+0B POD!)
        // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): lazy 1st-miss elision skips
        // touching cold `rt_gate_misses[slot]` on 1st miss (`old_head == RT_HEAD_EMPTY20`)!
        ctrl->diag_rt_merge_misses += 1ULL;
        if (rt_gate_misses != nullptr) {
            if (old_head == RT_HEAD_EMPTY20) {
                if (ctrl->diag_rt_max_gate_misses < 1u) ctrl->diag_rt_max_gate_misses = 1u;
            } else {
                uint32_t raw_gm = gc_ld_ca_u32(&rt_gate_misses[slot]);
                uint32_t gcnt = 2u;
                if ((raw_gm >> 20) == tep) {
                    gcnt = (raw_gm & RT_HEAD_EMPTY20) + 1u;
                    if (gcnt > RT_HEAD_EMPTY20) gcnt = RT_HEAD_EMPTY20;
                }
                rt_gate_misses[slot] = (tep << 20) | gcnt;
                if (gcnt > ctrl->diag_rt_max_gate_misses) ctrl->diag_rt_max_gate_misses = gcnt;
            }
        }

        uint32_t chain_len = 0u;
        uint32_t cur = old_head;
        while (cur != RT_HEAD_EMPTY20) {
            RtRecSlot ex = ld_rtrec(cur);
            ++chain_len;
            if (ex.p_first == p_first && ex.p_len32 == p_len32 && ex.p_fc_kind == p_fc_kind) {
                bool touch = (static_cast<uint64_t>(rec.lo) <= static_cast<uint64_t>(ex.hi) + 1ULL) &&
                             (static_cast<uint64_t>(ex.lo)  <= static_cast<uint64_t>(rec.hi) + 1ULL);
                if (touch) {
                    bool peq = (ex.p == rec.p);
                    if (!peq) {
                        int32_t err = rope_eq(ex.p, rec.p, peq);
                        if (err != RT_ERR_OK) return err;
                    }
                    if (peq) {
                        if (ex.lo <= rec.lo && rec.hi <= ex.hi) {
                            ctrl->diag_rt_subsumed += 1ULL;
                            return RT_ERR_OK;
                        }
                        bool qeq = (ex.q == rec.q);
                        if (!qeq) {
                            int32_t err = rope_eq(ex.q, rec.q, qeq);
                            if (err != RT_ERR_OK) return err;
                        }
                        if (qeq) {
                            rt_recs[cur].lo = (ex.lo < rec.lo) ? ex.lo : rec.lo;
                            rt_recs[cur].hi = (ex.hi > rec.hi) ? ex.hi : rec.hi;
                            rt_heads[slot].or_sym_mask(rec_mask);
                            ctrl->diag_rt_merges += 1ULL;
                            return RT_ERR_OK;
                        }
                    }
                }
            }
            cur = ex.next;
        }
        if (chain_len >= DAG_MAX_CHAIN_LEN) {
            ctrl->diag_rt_chain_capped += 1ULL;
            return RT_ERR_OK;
        }
        uint32_t rlen = ctrl->rt_rec_len;
        uint32_t max_rec = (ctrl->rt_rec_cap < RT_HEAD_EMPTY20) ? ctrl->rt_rec_cap : RT_HEAD_EMPTY20;
        if (rlen >= max_rec) {
            flush_rt_table_only();
            tep = ctrl->rt_table_epoch;
            rlen = 0u;
            old_head = RT_HEAD_EMPTY20;
            old_mask = 0u;
            chain_len = 0u;
            if (rt_gate_misses != nullptr) {
                if (ctrl->diag_rt_max_gate_misses < 1u) ctrl->diag_rt_max_gate_misses = 1u;
            }
        }
        rt_recs[rlen] = RtRecSlot{rec.p, rec.q, rec.lo, rec.hi, old_head, p_first, p_len32, p_fc_kind};
        ctrl->rt_rec_len = rlen + 1u;
        rt_heads[slot] = RtHeadSlot::pack(tep, rlen, old_mask | rec_mask);
        if (old_head == RT_HEAD_EMPTY20) {
            uint32_t ag = ctrl->diag_rt_active_gates + 1u;
            ctrl->diag_rt_active_gates = ag;
            if (ag > ctrl->diag_rt_peak_active_gates) ctrl->diag_rt_peak_active_gates = ag;
        }
        ctrl->diag_rt_inserts += 1ULL;
        uint32_t nw = chain_len + 1u;
        if (nw > ctrl->diag_rt_max_w) ctrl->diag_rt_max_w = nw;
        return RT_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // 6. Exact Compressed Atomic Step, `pow1` Step, & `RangeRec` Composition
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t atomic_step(
        uint32_t e, bool inv, uint32_t x, uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        DagRopeHead rnx = ld_rope_head(x);
        uint32_t s0 = rnx.first_sym;
        if (s0 > e) {
            out_rid = x;
            out_rec = RtRecVal{DAG_RID_EMPTY, DAG_RID_EMPTY, e + 1u, DAG_SYM_INF};
            return RT_ERR_OK;
        }
        if (!inv) {
            if (s0 > 0u) {
                uint32_t re = 0u;
                int32_t err = mk_run(e, 1ULL, re);
                if (err != RT_ERR_OK) return err;
                err = concat(re, x, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_EMPTY, re, 1u, e};
                return RT_ERR_OK;
            }
            if (rnx.first_cnt > 1ULL) {
                int32_t err = shift_first_cnt(x, -1LL, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_ZERO, DAG_RID_EMPTY, 0u, e - 1u};
                return RT_ERR_OK;
            }
            if (ld_rope_lkh(x).len() == RtU128::from_u64(1ULL)) {
                uint32_t re = 0u, r0e = 0u, re0 = 0u;
                int32_t err = atom_ids(e, re, r0e, re0);
                if (err != RT_ERR_OK) return err;
                out_rid = re0;
                out_rec = RtRecVal{DAG_RID_ZERO, re0, e + 1u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            // v0.9 (57F) single-pass left-spine walk (eliminates double descent `char_at` + `drop_left_run`/`replace_prefix`!)
            uint32_t* sbuf = get_spine_buf();
            uint32_t cur = x;
            uint32_t slen = 0u;
            while (ld_rope_lkh(cur).kind() == DAG_ROPE_CAT) {
                if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                sbuf[slen++] = ld_rope_b(cur);
                cur = ld_rope_a(cur);
            }
            uint32_t top_sib = ld_buf_u32(&sbuf[slen - 1u]);
            DagRopeHead top_hd = ld_rope_head(top_sib);
            uint32_t s1 = top_hd.first_sym;
            if (s1 < e) {
                int32_t err = splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_ZERO, DAG_RID_EMPTY, 0u, e - 1u};
                return RT_ERR_OK;
            }
            uint32_t re = 0u, r0e = 0u, re0 = 0u;
            int32_t err = atom_ids(e, re, r0e, re0);
            if (err != RT_ERR_OK) return err;
            if (s1 == e) {
                uint32_t cur_rem = DAG_RID_EMPTY;
                if (top_hd.first_cnt > 1ULL) {
                    err = shift_first_cnt(top_sib, -1LL, cur_rem);
                } else {
                    err = drop_left_run(top_sib, cur_rem);
                }
                if (err != RT_ERR_OK) return err;
                err = splice_head_and_spine(re0, cur_rem, slen - 1u, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{r0e, re0, 0u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            err = splice_head_and_spine(re0, DAG_RID_EMPTY, slen, out_rid);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{DAG_RID_ZERO, re0, e + 1u, DAG_SYM_INF};
            return RT_ERR_OK;
        } else {
            if (s0 < e) {
                int32_t err = concat(DAG_RID_ZERO, x, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_EMPTY, DAG_RID_ZERO, 0u, e - 1u};
                return RT_ERR_OK;
            }
            if (rnx.first_cnt > 1ULL) {
                uint32_t re = 0u;
                int32_t err = mk_run(e, 1ULL, re);
                if (err != RT_ERR_OK) return err;
                err = shift_first_cnt(x, -1LL, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{re, DAG_RID_EMPTY, 1u, e};
                return RT_ERR_OK;
            }
            if (ld_rope_lkh(x).len() == RtU128::from_u64(1ULL)) {
                uint32_t re = 0u;
                int32_t err = mk_run(e, 1ULL, re);
                if (err != RT_ERR_OK) return err;
                out_rid = DAG_RID_EMPTY;
                out_rec = RtRecVal{re, DAG_RID_EMPTY, 1u, e};
                return RT_ERR_OK;
            }
            // v0.9 (57F) single-pass left-spine walk!
            uint32_t* sbuf = get_spine_buf();
            uint32_t cur = x;
            uint32_t slen = 0u;
            while (ld_rope_lkh(cur).kind() == DAG_ROPE_CAT) {
                if (slen >= RT_SPINE_CAP) return RT_ERR_OVERFLOW;
                sbuf[slen++] = ld_rope_b(cur);
                cur = ld_rope_a(cur);
            }
            uint32_t top_sib = ld_buf_u32(&sbuf[slen - 1u]);
            DagRopeHead  top_hd  = ld_rope_head(top_sib);
            DagRopeLenKH top_lkh = ld_rope_lkh(top_sib);
            uint32_t s1 = top_hd.first_sym;
            if (s1 > 0u) {
                uint32_t re = 0u;
                int32_t err = mk_run(e, 1ULL, re);
                if (err != RT_ERR_OK) return err;
                err = splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{re, DAG_RID_EMPTY, 1u, e};
                return RT_ERR_OK;
            }
            uint32_t re = 0u, r0e = 0u, re0 = 0u;
            int32_t err = atom_ids(e, re, r0e, re0);
            if (err != RT_ERR_OK) return err;
            if (top_hd.first_cnt > 1ULL) {
                // s2 == 0 <= e!
                uint32_t cur_rem = DAG_RID_EMPTY;
                err = shift_first_cnt(top_sib, -1LL, cur_rem);
                if (err != RT_ERR_OK) return err;
                err = splice_head_and_spine(r0e, cur_rem, slen - 1u, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{re0, r0e, 0u, e};
                return RT_ERR_OK;
            }
            bool top_is_len1 = (top_lkh.len() == RtU128::from_u64(1ULL));
            uint32_t s2 = DAG_SYM_INF;
            if (top_is_len1) {
                if (slen >= 2u) {
                    s2 = ld_rope_first_sym(ld_buf_u32(&sbuf[slen - 2u]));
                }
            } else {
                s2 = char_at_fast(top_sib, RtU128::from_u64(1ULL));
            }
            if (s2 > e) {
                err = splice_head_and_spine(DAG_RID_EMPTY, DAG_RID_EMPTY, slen, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{re0, DAG_RID_ZERO, e + 1u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            uint32_t cur_rem = DAG_RID_EMPTY;
            if (!top_is_len1) {
                err = drop_left_run(top_sib, cur_rem);
                if (err != RT_ERR_OK) return err;
            }
            err = splice_head_and_spine(r0e, cur_rem, slen - 1u, out_rid);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{re0, r0e, 0u, e};
            return RT_ERR_OK;
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t pow1_step(
        int64_t k, uint32_t x, uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        DagRopeHead rnx = ld_rope_head(x);
        uint32_t s0 = rnx.first_sym;
        if (s0 > 1u) {
            out_rid = x;
            out_rec = RtRecVal{DAG_RID_EMPTY, DAG_RID_EMPTY, 2u, DAG_SYM_INF};
            return RT_ERR_OK;
        }
        uint64_t c0 = rnx.first_cnt;
        if (k > 0LL) {
            uint64_t m = static_cast<uint64_t>(k);
            if (s0 == 1u) {
                uint32_t q = 0u;
                int32_t err = mk_run(1u, m, q);
                if (err != RT_ERR_OK) return err;
                err = shift_first_cnt(x, k, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_EMPTY, q, 1u, 1u};
                return RT_ERR_OK;
            }
            if (c0 > m) {
                uint64_t mp1 = 0ULL;
                if (!gc_chk_add_u64(m, 1ULL, mp1)) return RT_ERR_OVERFLOW;
                uint32_t p = 0u;
                int32_t err = mk_run(0u, mp1, p);
                if (err != RT_ERR_OK) return err;
                err = shift_first_cnt(x, -k, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{p, DAG_RID_ZERO, 0u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            uint64_t r = m - (c0 - 1ULL);
            uint32_t s1 = char_at(x, RtU128::from_u64(c0));
            uint32_t r1r = 0u, q = 0u;
            int32_t err = mk_run(1u, r, r1r);
            if (err != RT_ERR_OK) return err;
            err = concat(r1r, DAG_RID_ZERO, q);
            if (err != RT_ERR_OK) return err;
            if (s1 > 1u) {
                uint32_t p = 0u;
                err = mk_run(0u, c0, p);
                if (err != RT_ERR_OK) return err;
                err = replace_prefix(x, RtU128::from_u64(c0), q, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{p, q, 2u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            uint32_t r0c = 0u, r11 = 0u, p = 0u;
            err = mk_run(0u, c0, r0c);
            if (err != RT_ERR_OK) return err;
            err = mk_run(1u, 1ULL, r11);
            if (err != RT_ERR_OK) return err;
            err = concat(r0c, r11, p);
            if (err != RT_ERR_OK) return err;
            err = replace_prefix(x, RtU128::add(RtU128::from_u64(c0), RtU128::from_u64(1ULL)), q, out_rid);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
            return RT_ERR_OK;
        } else {
            uint64_t m = static_cast<uint64_t>(-k);
            if (s0 == 0u) {
                uint32_t q = 0u;
                int32_t err = mk_run(0u, m, q);
                if (err != RT_ERR_OK) return err;
                err = shift_first_cnt(x, static_cast<int64_t>(m), out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{DAG_RID_EMPTY, q, 0u, 0u};
                return RT_ERR_OK;
            }
            if (c0 > m) {
                uint64_t mp1 = 0ULL;
                if (!gc_chk_add_u64(m, 1ULL, mp1)) return RT_ERR_OVERFLOW;
                uint32_t p = 0u, q = 0u;
                int32_t err = mk_run(1u, mp1, p);
                if (err != RT_ERR_OK) return err;
                err = mk_run(1u, 1ULL, q);
                if (err != RT_ERR_OK) return err;
                err = shift_first_cnt(x, -static_cast<int64_t>(m), out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            uint64_t r = m - (c0 - 1ULL);
            RtU128 c0p1 = RtU128::add(RtU128::from_u64(c0), RtU128::from_u64(1ULL));
            uint32_t s2 = char_at(x, c0p1);
            uint32_t r1c = 0u, p = 0u;
            int32_t err = mk_run(1u, c0, r1c);
            if (err != RT_ERR_OK) return err;
            err = concat(r1c, DAG_RID_ZERO, p);
            if (err != RT_ERR_OK) return err;
            if (s2 > 1u) {
                uint32_t q = 0u;
                err = mk_run(0u, r, q);
                if (err != RT_ERR_OK) return err;
                err = replace_prefix(x, c0p1, q, out_rid);
                if (err != RT_ERR_OK) return err;
                out_rec = RtRecVal{p, q, 2u, DAG_SYM_INF};
                return RT_ERR_OK;
            }
            uint32_t r0r = 0u, r11 = 0u, q = 0u;
            err = mk_run(0u, r, r0r);
            if (err != RT_ERR_OK) return err;
            err = mk_run(1u, 1ULL, r11);
            if (err != RT_ERR_OK) return err;
            err = concat(r0r, r11, q);
            if (err != RT_ERR_OK) return err;
            err = replace_prefix(x, c0p1, q, out_rid);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{p, q, 0u, 1u};
            return RT_ERR_OK;
        }
    }

    __host__ __device__ __forceinline__ int32_t compose_rec(
        RtRecVal r1, RtRecVal r2, RtRecVal& out_rec
    ) const {
        // Sprint 66F (`v13`, ported from `65F` `v0.9.0`): zero-length fast-paths
        // skip `ld_rope_lkh` & `replace_prefix` when `r1.q` or `r2.p` is empty!
        if (r1.q == DAG_RID_EMPTY) {
            if (r2.p == DAG_RID_EMPTY) {
                uint32_t lo = (r1.lo > r2.lo) ? r1.lo : r2.lo;
                uint32_t hi = (r1.hi < r2.hi) ? r1.hi : r2.hi;
                out_rec = RtRecVal{r1.p, r2.q, lo, hi};
                return RT_ERR_OK;
            }
            uint32_t p = 0u;
            int32_t err = concat(r1.p, r2.p, p);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{p, r2.q, r2.lo, r2.hi};
            return RT_ERR_OK;
        }
        if (r2.p == DAG_RID_EMPTY) {
            uint32_t q = 0u;
            int32_t err = concat(r2.q, r1.q, q);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{r1.p, q, r1.lo, r1.hi};
            return RT_ERR_OK;
        }
        RtU128 lq1 = ld_rope_lkh(r1.q).len();
        RtU128 lp2 = ld_rope_lkh(r2.p).len();
        if (lq1 == lp2) {
            uint32_t lo = (r1.lo > r2.lo) ? r1.lo : r2.lo;
            uint32_t hi = (r1.hi < r2.hi) ? r1.hi : r2.hi;
            out_rec = RtRecVal{r1.p, r2.q, lo, hi};
            return RT_ERR_OK;
        }
        if (lq1 > lp2) {
            uint32_t q = 0u;
            int32_t err = replace_prefix(r1.q, lp2, r2.q, q);
            if (err != RT_ERR_OK) return err;
            out_rec = RtRecVal{r1.p, q, r1.lo, r1.hi};
            return RT_ERR_OK;
        }
        uint32_t p = 0u;
        int32_t err = replace_prefix(r2.p, lq1, r1.p, p);
        if (err != RT_ERR_OK) return err;
        out_rec = RtRecVal{p, r2.q, r2.lo, r2.hi};
        return RT_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // 6B. Track 68F1 Highway #4: Conjugated-Power & `RtRecVal` Orbit Jump (`LOCAL: 0`)
    //     100% Proved-Sound (`theorem_compRope_range_compose_exact`), zero recursion,
    //     zero dynamic malloc, zero local arrays!
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t dag_rope_repeat_pow(
        uint32_t u, uint64_t exp, uint32_t& out_rid
    ) const {
        if (u == DAG_RID_EMPTY || exp == 0ULL) { out_rid = DAG_RID_EMPTY; return RT_ERR_OK; }
        if (exp == 1ULL) { out_rid = u; return RT_ERR_OK; }
        DagRopeLenKH lk = ld_rope_lkh(u);
        if (lk.kind() == DAG_ROPE_RUN) {
            DagRopeHead hd = ld_rope_head(u);
            if (hd.first_cnt > 0ULL && exp <= (0xFFFFFFFFFFFFFFFFULL / hd.first_cnt)) {
                return mk_run(hd.first_sym, hd.first_cnt * exp, out_rid);
            }
            return RT_ERR_OVERFLOW;
        }
        uint32_t acc = DAG_RID_EMPTY;
        uint32_t base = u;
        uint64_t rem = exp;
        while (rem > 0ULL) {
            if ((rem & 1ULL) != 0ULL) {
                int32_t err = concat(acc, base, acc);
                if (err != RT_ERR_OK) return err;
            }
            rem >>= 1;
            if (rem > 0ULL) {
                int32_t err = concat(base, base, base);
                if (err != RT_ERR_OK) return err;
            }
        }
        out_rid = acc;
        return RT_ERR_OK;
    }

    // Pure read-only 1-level `cat` split helper
    __host__ __device__ __forceinline__ bool split_cat_dir(
        int32_t w, int32_t& out_l, int32_t& out_r
    ) const {
        if (w == RW_ID || w == RW_UNKNOWN) return false;
        RwNodeSlot nd = ld_dag(rw_abs_u32(w));
        if (nd.kind != RW_KIND_CAT) return false;
        bool inv = (w < 0);
        out_l = inv ? -nd.v() : nd.u();
        out_r = inv ? -nd.u() : nd.v();
        return true;
    }

    // Read-only O(s) unwinding of `w == L_acc ; base_g^{power} ; R_acc` (`power >= 2`, up to `2^{50}`!).
    // Uses strictly scalar registers (`l0..l3`, `r0..r3`) -> guaranteed `LOCAL: 0`!
    __host__ __device__ IN4IN_NOINLINE bool detect_conj_pow_rw(
        int32_t w, int32_t& out_base, uint64_t& out_pow,
        int32_t& l0, int32_t& l1, int32_t& l2, int32_t& l3, uint32_t& nl,
        int32_t& r0, int32_t& r1, int32_t& r2, int32_t& r3, uint32_t& nr
    ) const {
        int32_t cur = w;
        uint64_t pow_v = 1ULL;
        nl = 0u; nr = 0u;
        l0 = RW_ID; l1 = RW_ID; l2 = RW_ID; l3 = RW_ID;
        r0 = RW_ID; r1 = RW_ID; r2 = RW_ID; r3 = RW_ID;

        auto push_l = [&](int32_t f) -> bool {
            if (f == RW_ID) return true;
            if (nl >= 4u) return false;
            if (nl == 0u) l0 = f; else if (nl == 1u) l1 = f; else if (nl == 2u) l2 = f; else l3 = f;
            nl += 1u;
            return true;
        };
        auto push_r_front = [&](int32_t f) -> bool {
            if (f == RW_ID) return true;
            if (nr >= 4u) return false;
            r3 = r2; r2 = r1; r1 = r0; r0 = f;
            nr += 1u;
            return true;
        };

        for (int depth = 0; depth < 52; ++depth) {
            int32_t u = RW_ID, v = RW_ID;
            if (!split_cat_dir(cur, u, v)) break;
            if (pow_v >= (1ULL << 48)) break;

            // Shape 0: direct squaring `G ; G` (or `G^4` when both halves are `G ; G`)
            if (u == v) {
                int32_t ul0 = RW_ID, ur0 = RW_ID;
                if (split_cat_dir(u, ul0, ur0) && ul0 == ur0) {
                    cur = ul0;
                    pow_v <<= 2;
                } else {
                    cur = u;
                    pow_v <<= 1;
                }
                continue;
            }
            int32_t ul = RW_ID, ur = RW_ID, vl = RW_ID, vr = RW_ID;
            bool u_cat = split_cat_dir(u, ul, ur);
            bool v_cat = split_cat_dir(v, vl, vr);
            // Shape 0b (`69G3` / `v16` m-ary C_3 repetition): `(G ; G) ; G` or `G ; (G ; G)`
            if (u_cat && ul == ur && ur == v) {
                cur = v;
                pow_v *= 3ULL;
                continue;
            }
            if (v_cat && u == vl && vl == vr) {
                cur = u;
                pow_v *= 3ULL;
                continue;
            }
            int32_t fl = RW_ID, fr = RW_ID, g = RW_ID;
            uint64_t mult = 2ULL;
            bool matched = false;
            if (u_cat && v_cat && ur == vl) {
                fl = ul; g = ur; fr = vr; matched = true;
                // Check 3-ary conjugated `fl ; G ; G ; G ; fr` (`ul = fl' ; G` or `vr = G ; fr'`)
                int32_t a1 = RW_ID, a2 = RW_ID;
                if (split_cat_dir(ul, a1, a2) && a2 == g) {
                    fl = a1; mult = 3ULL;
                } else if (split_cat_dir(vr, a1, a2) && a1 == g) {
                    fr = a2; mult = 3ULL;
                }
            } else if (u_cat && ur == v) {
                fl = ul; g = v; fr = RW_ID; matched = true;
            } else if (v_cat && u == vl) {
                fl = RW_ID; g = u; fr = vr; matched = true;
            } else if (v_cat && vl == vr) {
                fl = u; g = vl; fr = RW_ID; matched = true;
            } else if (u_cat && ul == ur) {
                fl = RW_ID; g = ul; fr = v; matched = true;
            }
            if (!matched) break;
            // Inner conjugation levels require exact inverse wrappers (`fl == -fr`) so `(fl ; G^m ; -fl)^p == fl ; G^{mp} ; -fl`!
            if (pow_v > 1ULL && fl != -fr) break;
            if ((fl != RW_ID && nl >= 4u) || (fr != RW_ID && nr >= 4u)) break;
            push_l(fl);
            push_r_front(fr);
            cur = g;
            pow_v *= mult;
        }
        if (pow_v < 3ULL) return false;
        out_base = cur;
        out_pow  = pow_v;
        return true;
    }

    // Non-recursive sub-evaluator using `eval_stk[stk_base .. RT_EVAL_STK_CAP]` (ZERO recursion, LOCAL: 0!).
    // Evaluates `wid` on `in_rid` and returns BOTH `(out_rid, out_rec)` cleanly!
    __host__ __device__ IN4IN_NOINLINE int32_t eval_at_rec_flat(
        int32_t wid, uint32_t in_rid, uint32_t stk_base, uint64_t work_budget,
        uint64_t& io_ops, uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        if (wid == RW_ID) { out_rid = in_rid; out_rec = RtRecVal::id_all(); return RT_ERR_OK; }
        uint32_t sp = stk_base;
        int32_t  cur_w = wid;
        uint32_t cur_x = in_rid;
        uint32_t res_st = in_rid;
        RtRecVal res_rec = RtRecVal::id_all();
        uint64_t loc_fast_rej = 0ULL;

        while (true) {
            int32_t w = cur_w;
            uint32_t x = cur_x;
            bool have_rnx = false;
            uint32_t sx = 0u, xa = 0u;
            uint64_t fcx = 0ULL;
            while (true) {
                ctrl->diag_rt_eval_calls += 1ULL;
                if (w == RW_ID) { res_st = x; res_rec = RtRecVal::id_all(); break; }
                bool inv = (w < 0);
                uint32_t aid = rw_abs_u32(w);
                RwNodeSlot nd = ld_dag(aid);
                if (nd.kind == RW_KIND_ID) { res_st = x; res_rec = RtRecVal::id_all(); break; }
                if (nd.kind == RW_KIND_ATOM) {
                    if (++io_ops > work_budget) { ctrl->diag_budget_hits += 1ULL; return RT_ERR_BUDGET; }
                    int32_t err = atomic_step(nd.atom_e(), inv, x, res_st, res_rec);
                    if (err != RT_ERR_OK) return err;
                    break;
                }
                if (nd.kind == RW_KIND_POW1) {
                    if (++io_ops > work_budget) { ctrl->diag_budget_hits += 1ULL; return RT_ERR_BUDGET; }
                    if (nd.exp() > 9223372036854775807ULL) return RT_ERR_OVERFLOW;
                    int64_t ks = static_cast<int64_t>(nd.exp());
                    int32_t err = pow1_step(inv ? -ks : ks, x, res_st, res_rec);
                    if (err != RT_ERR_OK) return err;
                    break;
                }
                if (!have_rnx) {
                    DagRopeHead rnx = ld_rope_head(x);
                    sx = rnx.first_sym; fcx = rnx.first_cnt; xa = rnx.a;
                    have_rnx = true;
                }
                uint32_t mx = nd.max_idx;
                if (sx > mx) {
                    ctrl->diag_invisible_skips += 1ULL;
                    res_st = x;
                    res_rec = RtRecVal{DAG_RID_EMPTY, DAG_RID_EMPTY, mx + 1u, DAG_SYM_INF};
                    break;
                }
                if (sx == mx && mx >= 1u) {
                    uint8_t top_bit = (fcx == 1ULL)
                        ? (inv ? RW_FLAG_TOP_NEG_AT1 : RW_FLAG_TOP_POS_AT1)
                        : (inv ? RW_FLAG_TOP_NEG_OK  : RW_FLAG_TOP_POS_OK);
                    if ((nd.aff_flags & top_bit) != 0u) {
                        int64_t dm = 0LL, pm = 0LL;
                        ld_aff(aid).top_aff_dir(inv, dm, pm);
                        if (pm != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(fcx, pm)) {
                            ctrl->diag_aff_top_hits += 1ULL;
                            int32_t err = shift_first_cnt(x, dm, res_st);
                            if (err != RT_ERR_OK) return err;
                            if (pm == 0LL && dm >= 0LL) {
                                uint32_t q = DAG_RID_EMPTY;
                                if (dm > 0LL) {
                                    err = mk_run(mx, static_cast<uint64_t>(dm), q);
                                    if (err != RT_ERR_OK) return err;
                                }
                                res_rec = RtRecVal{DAG_RID_EMPTY, q, mx, mx};
                            } else {
                                if (pm > 0LL) return RT_ERR_OVERFLOW;
                                uint64_t k = static_cast<uint64_t>(1LL - pm);
                                uint64_t kd = 0ULL;
                                if (!rt_u64_add_i64_pos(k, dm, kd)) return RT_ERR_OVERFLOW;
                                uint32_t p = 0u, q = 0u;
                                err = mk_run(mx, k, p);
                                if (err != RT_ERR_OK) return err;
                                err = mk_run(mx, kd, q);
                                if (err != RT_ERR_OK) return err;
                                res_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
                            }
                            break;
                        }
                    }
                } else if (sx == 0u) {
                    uint8_t z_bit = (fcx == 1ULL)
                        ? (inv ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1)
                        : (inv ? RW_FLAG_Z_NEG_OK  : RW_FLAG_Z_POS_OK);
                    if ((nd.aff_flags & z_bit) != 0u) {
                        int64_t d0 = 0LL, p0 = 0LL;
                        ld_aff(aid).z_aff_dir(inv, d0, p0);
                        if (p0 != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(fcx, p0)) {
                            ctrl->diag_aff_z_hits += 1ULL;
                            int32_t err = shift_first_cnt(x, d0, res_st);
                            if (err != RT_ERR_OK) return err;
                            if (p0 == 0LL && d0 >= 0LL) {
                                uint32_t q = DAG_RID_EMPTY;
                                if (d0 > 0LL) {
                                    err = mk_run(0u, static_cast<uint64_t>(d0), q);
                                    if (err != RT_ERR_OK) return err;
                                }
                                res_rec = RtRecVal{DAG_RID_EMPTY, q, 0u, 0u};
                            } else {
                                if (p0 > 0LL) return RT_ERR_OVERFLOW;
                                uint64_t k0 = static_cast<uint64_t>(1LL - p0);
                                uint64_t k0d = 0ULL;
                                if (!rt_u64_add_i64_pos(k0, d0, k0d)) return RT_ERR_OVERFLOW;
                                uint32_t p = 0u, q = 0u;
                                err = mk_run(0u, k0, p);
                                if (err != RT_ERR_OK) return err;
                                err = mk_run(0u, k0d, q);
                                if (err != RT_ERR_OK) return err;
                                res_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
                            }
                            break;
                        }
                    }
                }
                uint32_t rt_hd = RT_HEAD_EMPTY20;
                if (rt_head_probe_sym(w, sx, rt_hd, loc_fast_rej)) {
                    uint32_t rout = 0u;
                    RtRecVal hrec{};
                    int32_t rc = rt_lookup_shallow(rt_hd, x, sx, fcx, xa, rout, hrec);
                    if (rc < 0) return rc;
                    if (rc > 0) {
                        ctrl->diag_rt_hits += 1ULL;
                        res_st = rout;
                        res_rec = hrec;
                        break;
                    }
                }
                ctrl->diag_rt_misses += 1ULL;
                if (++io_ops > work_budget) { ctrl->diag_budget_hits += 1ULL; return RT_ERR_BUDGET; }
                if (sp + 2u > RT_EVAL_STK_CAP) { ctrl->diag_stk_ovf += 1ULL; return RT_ERR_OVERFLOW; }
                int32_t u_dir = inv ? -nd.v() : nd.u();
                int32_t v_dir = inv ? -nd.u() : nd.v();
                st_eframe(sp++, RtEvalFrame{RTF_MERGE, {0u, 0u, 0u}, w, DAG_RID_EMPTY, DAG_RID_EMPTY, 0u, DAG_SYM_INF, {0u, 0u}});
                st_eframe(sp++, RtEvalFrame{RTF_SECOND, {0u, 0u, 0u}, v_dir, 0u, 0u, 0u, 0u, {0u, 0u}});
                w = u_dir;
            }
            bool cont = false;
            while (sp > stk_base) {
                RtEvalFrame fr = ld_eframe(--sp);
                if (fr.kind == RTF_MERGE) {
                    RtRecVal r1{fr.p_or_x, fr.q, fr.lo, fr.hi};
                    RtRecVal comp{};
                    int32_t err = compose_rec(r1, res_rec, comp);
                    if (err != RT_ERR_OK) return err;
                    res_rec = comp;
                    err = rt_insert(fr.w, res_rec);
                    if (err != RT_ERR_OK) return err;
                } else if (fr.kind == RTF_SECOND) {
                    if (sp > stk_base) patch_merge_frame(sp - 1u, res_rec);
                    cur_w = fr.w;
                    cur_x = res_st;
                    cont = true;
                    break;
                }
            }
            if (!cont) break;
        }
        if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
        out_rid = res_st;
        out_rec = res_rec;
        return RT_ERR_OK;
    }

    // Highway #4 Conjugated-Power & `RtRecVal` Orbit-Jump Accelerator (`LOCAL: 0`)!
    // Returns: 1 = accelerated hit (with exact `out_rid` & `out_rec` already cached in `w`),
    //          0 = decline (caller falls through to normal `eval_at` expansion),
    //        < 0 = error code (`RT_ERR_*`).
    __host__ __device__ IN4IN_NOINLINE int32_t try_eval_conj_pow_orbit(
        int32_t w, uint32_t in_rid, uint32_t stk_base, uint64_t work_budget,
        uint64_t& io_ops, uint32_t& out_rid, RtRecVal& out_rec
    ) const {
        if (stk_base + 64u >= RT_EVAL_STK_CAP) return 0;
        int32_t base_g = RW_ID;
        uint64_t power = 0ULL;
        int32_t l0, l1, l2, l3, r0, r1, r2, r3;
        uint32_t nl = 0u, nr = 0u;
        if (!detect_conj_pow_rw(w, base_g, power, l0, l1, l2, l3, nl, r0, r1, r2, r3, nr)) {
            return 0;
        }

        uint32_t cur_x = in_rid;
        RtRecVal pc_total = RtRecVal::id_all();

        // 1. Evaluate left wrappers `L_0 .. L_{nl-1}`
        for (uint32_t i = 0u; i < nl; ++i) {
            int32_t fw = (i == 0u) ? l0 : ((i == 1u) ? l1 : ((i == 2u) ? l2 : l3));
            uint32_t nx = 0u;
            RtRecVal nr_rec{};
            int32_t err = eval_at_rec_flat(fw, cur_x, stk_base, work_budget, io_ops, nx, nr_rec);
            if (err != RT_ERR_OK) return -err;
            err = compose_rec(pc_total, nr_rec, pc_total);
            if (err != RT_ERR_OK) return -err;
            cur_x = nx;
        }

        // 2. Evaluate `base_g^{power}` using exact `RtRecVal` orbit jumps!
        uint64_t rem = power;
        uint32_t no_jump_steps = 0u;
        while (rem > 0ULL) {
            uint32_t x1 = 0u;
            RtRecVal rec1{};
            int32_t err = eval_at_rec_flat(base_g, cur_x, stk_base, work_budget, io_ops, x1, rec1);
            if (err != RT_ERR_OK) return -err;

            if (rem >= 2ULL) {
                // Jump 1: Exact fixed-point piece (`p == q`) -> jump ALL `rem` steps in O(1)!
                bool pq_eq = (rec1.p == rec1.q);
                if (!pq_eq && rec1.p != DAG_RID_EMPTY && rec1.q != DAG_RID_EMPTY) {
                    err = rope_eq(rec1.p, rec1.q, pq_eq);
                    if (err != RT_ERR_OK) return -err;
                }
                if (pq_eq) {
                    err = compose_rec(pc_total, rec1, pc_total);
                    if (err != RT_ERR_OK) return -err;
                    ctrl->diag_comb_orbit_jumps += 1ULL;
                    ctrl->diag_comb_orbit_steps_skipped += (rem - 1ULL);
                    ctrl->diag_fixed_germ_jumps += 1ULL;
                    ctrl->diag_fixed_germ_steps_skipped += (rem - 1ULL);
                    cur_x = x1;
                    rem = 0ULL;
                    break;
                }

                // Jump 2: Pure prefix prepend (`p == EMPTY && q != EMPTY && first_sym(q) in [lo, hi]`)
                if (rec1.p == DAG_RID_EMPTY && rec1.q != DAG_RID_EMPTY) {
                    uint32_t qf = ld_rope_first_sym(rec1.q);
                    if (qf >= rec1.lo && qf <= rec1.hi) {
                        uint32_t qpow = DAG_RID_EMPTY;
                        err = dag_rope_repeat_pow(rec1.q, rem, qpow);
                        if (err == RT_ERR_OK) {
                            uint32_t xj = 0u;
                            err = concat(qpow, cur_x, xj);
                            if (err != RT_ERR_OK) return -err;
                            RtRecVal rj{DAG_RID_EMPTY, qpow, rec1.lo, rec1.hi};
                            err = compose_rec(pc_total, rj, pc_total);
                            if (err != RT_ERR_OK) return -err;
                            ctrl->diag_comb_orbit_jumps += 1ULL;
                            ctrl->diag_comb_orbit_steps_skipped += (rem - 1ULL);
                            ctrl->diag_fixed_germ_jumps += 1ULL;
                            ctrl->diag_fixed_germ_steps_skipped += (rem - 1ULL);
                            cur_x = xj;
                            rem = 0ULL;
                            break;
                        }
                    }
                }

                // Jump 3: Pure prefix drop (`q == EMPTY && p == RUN(sym, c) && sym in [lo, hi]`)
                if (rec1.q == DAG_RID_EMPTY && rec1.p != DAG_RID_EMPTY) {
                    DagRopeLenKH plk = ld_rope_lkh(rec1.p);
                    if (plk.kind() == DAG_ROPE_RUN) {
                        DagRopeHead phd = ld_rope_head(rec1.p);
                        DagRopeHead xhd = ld_rope_head(cur_x);
                        if (phd.first_sym == xhd.first_sym &&
                            phd.first_sym >= rec1.lo && phd.first_sym <= rec1.hi &&
                            phd.first_cnt > 0ULL && xhd.first_cnt > phd.first_cnt) {
                            uint64_t max_t = (xhd.first_cnt - 1ULL) / phd.first_cnt;
                            uint64_t tj = (rem < max_t) ? rem : max_t;
                            if (tj >= 2ULL && (tj * phd.first_cnt) <= 9223372036854775807ULL) {
                                uint64_t tot_drop = tj * phd.first_cnt;
                                uint32_t ptot = 0u, xj = 0u;
                                err = mk_run(phd.first_sym, tot_drop, ptot);
                                if (err != RT_ERR_OK) return -err;
                                err = shift_first_cnt(cur_x, -static_cast<int64_t>(tot_drop), xj);
                                if (err != RT_ERR_OK) return -err;
                                RtRecVal rj{ptot, DAG_RID_EMPTY, phd.first_sym, phd.first_sym};
                                err = compose_rec(pc_total, rj, pc_total);
                                if (err != RT_ERR_OK) return -err;
                                ctrl->diag_comb_orbit_jumps += 1ULL;
                                ctrl->diag_comb_orbit_steps_skipped += (tj - 1ULL);
                                ctrl->diag_fixed_germ_jumps += 1ULL;
                                ctrl->diag_fixed_germ_steps_skipped += (tj - 1ULL);
                                cur_x = xj;
                                rem -= tj;
                                no_jump_steps = 0u;
                                continue;
                            }
                        }
                    }
                }

                // Jump 4 & 5: Contracting (`p` prefix of `q`) or Expanding (`q` prefix of `p`) prefix-germ jump!
                if (rec1.p != DAG_RID_EMPTY && rec1.q != DAG_RID_EMPTY) {
                    RtU128 plen = ld_rope_lkh(rec1.p).len();
                    RtU128 qlen = ld_rope_lkh(rec1.q).len();
                    if (plen < qlen) {
                        bool is_pref = false;
                        if (prefix_hash(rec1.q, plen) == ld_rope_h1(rec1.p)) {
                            err = slice_eq(rec1.q, RtU128::zero(), rec1.p, RtU128::zero(), plen, is_pref);
                            if (err != RT_ERR_OK) return -err;
                        }
                        if (is_pref) {
                            uint32_t d_rid = DAG_RID_EMPTY;
                            err = drop_prefix(rec1.q, plen, d_rid);
                            if (err == RT_ERR_OK && d_rid != DAG_RID_EMPTY) {
                                uint32_t df = ld_rope_first_sym(d_rid);
                                if (df >= rec1.lo && df <= rec1.hi) {
                                    uint32_t dpow = DAG_RID_EMPTY;
                                    err = dag_rope_repeat_pow(d_rid, rem, dpow);
                                    if (err == RT_ERR_OK) {
                                        uint32_t new_q = 0u, xj = 0u;
                                        err = concat(rec1.p, dpow, new_q);
                                        if (err != RT_ERR_OK) return -err;
                                        err = replace_prefix(cur_x, plen, new_q, xj);
                                        if (err != RT_ERR_OK) return -err;
                                        RtRecVal rj{rec1.p, new_q, rec1.lo, rec1.hi};
                                        err = compose_rec(pc_total, rj, pc_total);
                                        if (err != RT_ERR_OK) return -err;
                                        ctrl->diag_comb_orbit_jumps += 1ULL;
                                        ctrl->diag_comb_orbit_steps_skipped += (rem - 1ULL);
                                        ctrl->diag_fixed_germ_jumps += 1ULL;
                                        ctrl->diag_fixed_germ_steps_skipped += (rem - 1ULL);
                                        cur_x = xj;
                                        rem = 0ULL;
                                        break;
                                    }
                                }
                            }
                        }
                    } else if (qlen < plen) {
                        bool is_pref = false;
                        if (prefix_hash(rec1.p, qlen) == ld_rope_h1(rec1.q)) {
                            err = slice_eq(rec1.p, RtU128::zero(), rec1.q, RtU128::zero(), qlen, is_pref);
                            if (err != RT_ERR_OK) return -err;
                        }
                        if (is_pref) {
                            uint32_t d_rid = DAG_RID_EMPTY;
                            err = drop_prefix(rec1.p, qlen, d_rid);
                            if (err == RT_ERR_OK && d_rid != DAG_RID_EMPTY) {
                                if (ld_rope_lkh(d_rid).kind() == DAG_ROPE_RUN) {
                                    DagRopeHead dhd = ld_rope_head(d_rid);
                                    if (dhd.first_sym >= rec1.lo && dhd.first_sym <= rec1.hi && dhd.first_cnt > 0ULL) {
                                        uint32_t tail1 = DAG_RID_EMPTY;
                                        err = drop_prefix(x1, qlen, tail1);
                                        if (err == RT_ERR_OK && tail1 != DAG_RID_EMPTY) {
                                            DagRopeHead thd = ld_rope_head(tail1);
                                            if (thd.first_sym == dhd.first_sym && thd.first_cnt > dhd.first_cnt) {
                                                uint64_t max_ex = (thd.first_cnt - 1ULL) / dhd.first_cnt;
                                                uint64_t t_ex = ((rem - 1ULL) < max_ex) ? (rem - 1ULL) : max_ex;
                                                uint64_t t_tot = 1ULL + t_ex;
                                                if (t_ex >= 1ULL && (t_tot * dhd.first_cnt) <= 9223372036854775807ULL) {
                                                    uint32_t drun = 0u, ptot = 0u, t_after = 0u, xj = 0u;
                                                    err = mk_run(dhd.first_sym, t_tot * dhd.first_cnt, drun);
                                                    if (err != RT_ERR_OK) return -err;
                                                    err = concat(rec1.q, drun, ptot);
                                                    if (err != RT_ERR_OK) return -err;
                                                    err = shift_first_cnt(tail1, -static_cast<int64_t>(t_ex * dhd.first_cnt), t_after);
                                                    if (err != RT_ERR_OK) return -err;
                                                    err = concat(rec1.q, t_after, xj);
                                                    if (err != RT_ERR_OK) return -err;
                                                    RtRecVal rj{ptot, rec1.q, dhd.first_sym, dhd.first_sym};
                                                    err = compose_rec(pc_total, rj, pc_total);
                                                    if (err != RT_ERR_OK) return -err;
                                                    ctrl->diag_comb_orbit_jumps += 1ULL;
                                                    ctrl->diag_comb_orbit_steps_skipped += t_ex;
                                                    ctrl->diag_fixed_germ_jumps += 1ULL;
                                                    ctrl->diag_fixed_germ_steps_skipped += t_ex;
                                                    cur_x = xj;
                                                    rem -= t_tot;
                                                    no_jump_steps = 0u;
                                                    continue;
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    // `69G3` / `v16` Multi-Symbol Expanding Cell `FixedGermJump` (`O(log rem)`):
                                    // `p = q ++ d` where `d` is a multi-symbol block with `first_sym(d) in [lo, hi]`!
                                    uint32_t df = ld_rope_first_sym(d_rid);
                                    RtU128 dlen = ld_rope_lkh(d_rid).len();
                                    if (df >= rec1.lo && df <= rec1.hi && dlen.fits_u64() && dlen.lo > 0ULL && dlen.lo <= 32ULL) {
                                        uint32_t tail1 = DAG_RID_EMPTY;
                                        err = drop_prefix(x1, qlen, tail1);
                                        if (err == RT_ERR_OK && tail1 != DAG_RID_EMPTY) {
                                            RtU128 t1len = ld_rope_lkh(tail1).len();
                                            // Find max `t_ex >= 1` (`t_ex <= rem - 1`) such that `d^{t_ex}` is strict prefix of `tail1`
                                            // (leaving at least 1 trailing symbol matching `[lo, hi]` at `t_ex` so each step's guard holds!)
                                            uint64_t best_ex = 0ULL;
                                            uint32_t best_dpow = DAG_RID_EMPTY;
                                            uint64_t probe = 1ULL;
                                            while (probe <= (rem - 1ULL)) {
                                                uint64_t need = probe * dlen.lo;
                                                if (need / dlen.lo != probe) break;
                                                RtU128 need128 = RtU128::from_u64(need);
                                                if (!(need128 < t1len)) break;
                                                uint32_t dp = DAG_RID_EMPTY;
                                                if (dag_rope_repeat_pow(d_rid, probe, dp) != RT_ERR_OK) break;
                                                bool m_ok = false;
                                                if (prefix_hash(tail1, need128) == ld_rope_h1(dp)) {
                                                    if (slice_eq(tail1, RtU128::zero(), dp, RtU128::zero(), need128, m_ok) != RT_ERR_OK) break;
                                                }
                                                if (!m_ok) break;
                                                best_ex = probe;
                                                best_dpow = dp;
                                                if (probe > ((rem - 1ULL) >> 1)) break;
                                                probe <<= 1;
                                            }
                                            if (best_ex >= 1ULL) {
                                                uint32_t t_after = DAG_RID_EMPTY;
                                                RtU128 drop_len = RtU128::from_u64(best_ex * dlen.lo);
                                                err = drop_prefix(tail1, drop_len, t_after);
                                                if (err == RT_ERR_OK && t_after != DAG_RID_EMPTY) {
                                                    uint32_t taf = ld_rope_first_sym(t_after);
                                                    if (taf >= rec1.lo && taf <= rec1.hi) {
                                                        uint32_t drun_tot = 0u, ptot = 0u, xj = 0u;
                                                        err = concat(d_rid, best_dpow, drun_tot);
                                                        if (err != RT_ERR_OK) return -err;
                                                        err = concat(rec1.q, drun_tot, ptot);
                                                        if (err != RT_ERR_OK) return -err;
                                                        err = concat(rec1.q, t_after, xj);
                                                        if (err != RT_ERR_OK) return -err;
                                                        RtRecVal rj{ptot, rec1.q, rec1.lo, rec1.hi};
                                                        err = compose_rec(pc_total, rj, pc_total);
                                                        if (err != RT_ERR_OK) return -err;
                                                        ctrl->diag_comb_orbit_jumps += 1ULL;
                                                        ctrl->diag_comb_orbit_steps_skipped += best_ex;
                                                        ctrl->diag_fixed_germ_jumps += 1ULL;
                                                        ctrl->diag_fixed_germ_steps_skipped += best_ex;
                                                        cur_x = xj;
                                                        rem -= (1ULL + best_ex);
                                                        no_jump_steps = 0u;
                                                        continue;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // Single-step commit (boundary step)
            err = compose_rec(pc_total, rec1, pc_total);
            if (err != RT_ERR_OK) return -err;
            cur_x = x1;
            rem -= 1ULL;
            no_jump_steps += 1u;
            // Bail out cleanly to normal recursive caching if power is large and orbit didn't jump!
            if (rem > 16ULL && no_jump_steps >= 8u) return 0;
        }

        // 3. Evaluate right wrappers `R_0 .. R_{nr-1}`
        for (uint32_t i = 0u; i < nr; ++i) {
            int32_t fw = (i == 0u) ? r0 : ((i == 1u) ? r1 : ((i == 2u) ? r2 : r3));
            uint32_t nx = 0u;
            RtRecVal nr_rec{};
            int32_t err = eval_at_rec_flat(fw, cur_x, stk_base, work_budget, io_ops, nx, nr_rec);
            if (err != RT_ERR_OK) return -err;
            err = compose_rec(pc_total, nr_rec, pc_total);
            if (err != RT_ERR_OK) return -err;
            cur_x = nx;
        }

        ctrl->diag_conj_pow_jumps += 1ULL;
        int32_t err = rt_insert(w, pc_total);
        if (err != RT_ERR_OK) return -err;
        out_rid = cur_x;
        out_rec = pc_total;
        return 1;
    }

    // -------------------------------------------------------------------------
    // 7. Stackless Compressed `RangeTable_DAG` Evaluator (`eval_at`)
    // -------------------------------------------------------------------------

    __host__ __device__ IN4IN_NOINLINE int32_t eval_at(
        int32_t wid, uint32_t in_rid, uint64_t work_budget, uint32_t& out_rid, uint64_t& out_ops
    ) const {
        if (wid == RW_ID) { out_rid = in_rid; out_ops = 0ULL; return RT_ERR_OK; }
        if (wid == RW_UNKNOWN || ropes == nullptr) return RT_ERR_OVERFLOW;
        ctrl->diag_rt_root_calls += 1ULL;

        // Direct single-load `RwNodeSlot` entry check (zero eval_stk / RangeTable overhead on leaves!)
        bool inv0 = (wid < 0);
        uint32_t aid0 = rw_abs_u32(wid);
        RwNodeSlot nd0 = ld_dag(aid0);
        if (nd0.kind == RW_KIND_ID) { ctrl->diag_rt_eval_calls += 1ULL; out_rid = in_rid; out_ops = 0ULL; return RT_ERR_OK; }
        if (nd0.kind == RW_KIND_ATOM) {
            ctrl->diag_rt_eval_calls += 1ULL;
            RtRecVal dummy{};
            int32_t err = atomic_step(nd0.atom_e(), inv0, in_rid, out_rid, dummy);
            out_ops = 1ULL;
            return err;
        }
        if (nd0.kind == RW_KIND_POW1) {
            ctrl->diag_rt_eval_calls += 1ULL;
            if (nd0.exp() > 9223372036854775807ULL) return RT_ERR_OVERFLOW;
            int64_t ks = static_cast<int64_t>(nd0.exp());
            RtRecVal dummy{};
            int32_t err = pow1_step(inv0 ? -ks : ks, in_rid, out_rid, dummy);
            out_ops = 1ULL;
            return err;
        }

        uint64_t loc_fast_rej = 0ULL;
        if (in_rid == DAG_RID_ZERO) {
            uint32_t hit = 0u;
            if (zero_memo_get(wid, hit)) {
                ctrl->diag_rt_eval_calls += 1ULL;
                ctrl->diag_zero_memo_hits += 1ULL;
                out_rid = hit;
                out_ops = 1ULL;
                return RT_ERR_OK;
            }
            // Zero-load affine pre-filter (`aff_flags` bit in `RwNodeSlot`) skips 32B `ld_aff` when `z_min < 0`!
            uint8_t z_at1_bit = inv0 ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1;
            if ((nd0.aff_flags & z_at1_bit) != 0u) {
                int64_t d0 = 0LL, p0 = 0LL;
                ld_aff(aid0).z_aff_dir(inv0, d0, p0);
                if (p0 != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(1ULL, p0)) {
                    ctrl->diag_rt_eval_calls += 1ULL;
                    ctrl->diag_aff_z_hits += 1ULL;
                    uint64_t nc = 0ULL;
                    if (!rt_u64_add_i64_pos(1ULL, d0, nc)) return RT_ERR_OVERFLOW;
                    int32_t err = mk_run(0u, nc, out_rid);
                    if (err != RT_ERR_OK) return err;
                    zero_memo_put(wid, out_rid);
                    out_ops = 1ULL;
                    return RT_ERR_OK;
                }
            }
            uint32_t rt_hd = RT_HEAD_EMPTY20;
            if (rt_head_probe_zero(wid, rt_hd, loc_fast_rej)) {
                uint32_t hout = 0u;
                int32_t rc = rt_lookup_zero_chain(rt_hd, hout);
                if (rc < 0) {
                    ctrl->diag_rt_eval_calls += 1ULL;
                    if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
                    return rc;
                }
                if (rc > 0) {
                    ctrl->diag_rt_eval_calls += 1ULL;
                    if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
                    ctrl->diag_rt_hits += 1ULL;
                    ctrl->diag_rt_zero_hits += 1ULL;
                    zero_memo_put(wid, hout);
                    out_rid = hout;
                    out_ops = 1ULL;
                    return RT_ERR_OK;
                }
            }
        } else {
            DagRopeHead rnx0 = ld_rope_head(in_rid);
            uint32_t mx0 = nd0.max_idx;
            uint32_t s0 = rnx0.first_sym;
            if (s0 > mx0) {
                ctrl->diag_rt_eval_calls += 1ULL;
                ctrl->diag_invisible_skips += 1ULL;
                out_rid = in_rid;
                out_ops = 0ULL;
                return RT_ERR_OK;
            }
            if (s0 == mx0 && mx0 >= 1u) {
                uint8_t top_bit = (rnx0.first_cnt == 1ULL)
                    ? (inv0 ? RW_FLAG_TOP_NEG_AT1 : RW_FLAG_TOP_POS_AT1)
                    : (inv0 ? RW_FLAG_TOP_NEG_OK  : RW_FLAG_TOP_POS_OK);
                if ((nd0.aff_flags & top_bit) != 0u) {
                    int64_t dm = 0LL, pm = 0LL;
                    ld_aff(aid0).top_aff_dir(inv0, dm, pm);
                    if (pm != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(rnx0.first_cnt, pm)) {
                        ctrl->diag_rt_eval_calls += 1ULL;
                        ctrl->diag_aff_top_hits += 1ULL;
                        int32_t err = shift_first_cnt(in_rid, dm, out_rid);
                        if (err != RT_ERR_OK) return err;
                        out_ops = 1ULL;
                        return RT_ERR_OK;
                    }
                }
            } else if (s0 == 0u) {
                uint8_t z_bit = (rnx0.first_cnt == 1ULL)
                    ? (inv0 ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1)
                    : (inv0 ? RW_FLAG_Z_NEG_OK  : RW_FLAG_Z_POS_OK);
                if ((nd0.aff_flags & z_bit) != 0u) {
                    int64_t d0 = 0LL, p0 = 0LL;
                    ld_aff(aid0).z_aff_dir(inv0, d0, p0);
                    if (p0 != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(rnx0.first_cnt, p0)) {
                        ctrl->diag_rt_eval_calls += 1ULL;
                        ctrl->diag_aff_z_hits += 1ULL;
                        int32_t err = shift_first_cnt(in_rid, d0, out_rid);
                        if (err != RT_ERR_OK) return err;
                        out_ops = 1ULL;
                        return RT_ERR_OK;
                    }
                }
            }
            uint32_t rt_hd = RT_HEAD_EMPTY20;
            if (rt_head_probe_sym(wid, s0, rt_hd, loc_fast_rej)) {
                uint32_t hout = 0u;
                RtRecVal hrec{};
                int32_t rc = rt_lookup_shallow(rt_hd, in_rid, s0, rnx0.first_cnt, rnx0.a, hout, hrec);
                if (rc < 0) {
                    ctrl->diag_rt_eval_calls += 1ULL;
                    if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
                    return rc;
                }
                if (rc > 0) {
                    ctrl->diag_rt_eval_calls += 1ULL;
                    if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
                    ctrl->diag_rt_hits += 1ULL;
                    out_rid = hout;
                    out_ops = 1ULL;
                    return RT_ERR_OK;
                }
            }
        }

        // Direct root-miss expansion + Sprint 64F tight register-scheduled left-spine descent!
        uint64_t ops = 1ULL;
        if (ops > work_budget) {
            if (loc_fast_rej != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
            ctrl->diag_rt_eval_calls += 1ULL;
            ctrl->diag_rt_misses += 1ULL;
            if (in_rid == DAG_RID_ZERO) ctrl->diag_rt_zero_misses += 1ULL;
            ctrl->diag_budget_hits += 1ULL;
            return RT_ERR_BUDGET;
        }
        int32_t u0_dir = inv0 ? -nd0.v() : nd0.u();
        int32_t v0_dir = inv0 ? -nd0.u() : nd0.v();
        uint32_t sp = 0u;
        int32_t  cur_w = u0_dir;
        uint32_t cur_x = in_rid;
        uint8_t  run_mode = (in_rid == DAG_RID_ZERO) ? RTF_EVAL_ZERO : RTF_EVAL;
        if (in_rid == DAG_RID_ZERO) {
            st_eframe(sp++, RtEvalFrame{RTF_STORE_ZERO,       {0u, 0u, 0u}, wid,    0u, 0u, 0u, 0u, {0u, 0u}});
            st_eframe(sp++, RtEvalFrame{RTF_SECOND_FROM_ZERO, {0u, 0u, 0u}, v0_dir, 0u, 0u, 0u, 0u, {0u, 0u}});
        } else {
            st_eframe(sp++, RtEvalFrame{RTF_MERGE,  {0u, 0u, 0u}, wid,    DAG_RID_EMPTY, DAG_RID_EMPTY, 0u, DAG_SYM_INF, {0u, 0u}});
            st_eframe(sp++, RtEvalFrame{RTF_SECOND, {0u, 0u, 0u}, v0_dir, 0u, 0u, 0u, 0u, {0u, 0u}});
        }

        uint32_t res_st = in_rid;
        RtRecVal res_rec = RtRecVal::id_all();

        // Register-buffered telemetry (flushed ONCE on exit!)
        uint64_t loc_rt_hits      = 0ULL;
        uint64_t loc_rt_zero_hits = 0ULL;
        uint64_t loc_rt_misses    = 1ULL;
        uint64_t loc_zero_misses  = (in_rid == DAG_RID_ZERO) ? 1ULL : 0ULL;
        uint64_t loc_eval_calls   = 1ULL;
        uint64_t loc_aff_top      = 0ULL;
        uint64_t loc_aff_z        = 0ULL;
        uint64_t loc_inv_skips    = 0ULL;
        uint64_t loc_zm_hits      = 0ULL;

        auto flush_diags = [&]() {
            if (loc_rt_hits      != 0ULL) ctrl->diag_rt_hits         += loc_rt_hits;
            if (loc_rt_zero_hits != 0ULL) ctrl->diag_rt_zero_hits    += loc_rt_zero_hits;
            if (loc_rt_misses    != 0ULL) ctrl->diag_rt_misses       += loc_rt_misses;
            if (loc_zero_misses  != 0ULL) ctrl->diag_rt_zero_misses  += loc_zero_misses;
            if (loc_eval_calls   != 0ULL) ctrl->diag_rt_eval_calls   += loc_eval_calls;
            if (loc_fast_rej     != 0ULL) ctrl->diag_rt_fast_rejects += loc_fast_rej;
            if (loc_aff_top      != 0ULL) ctrl->diag_aff_top_hits    += loc_aff_top;
            if (loc_aff_z        != 0ULL) ctrl->diag_aff_z_hits      += loc_aff_z;
            if (loc_inv_skips    != 0ULL) ctrl->diag_invisible_skips += loc_inv_skips;
            if (loc_zm_hits      != 0ULL) ctrl->diag_zero_memo_hits  += loc_zm_hits;
        };

        while (true) {
            if (run_mode == RTF_EVAL_ZERO) {
                int32_t w = cur_w;
                while (true) {
                    loc_eval_calls += 1ULL;
                    if (w == RW_ID) { res_st = DAG_RID_ZERO; break; }
                    uint32_t zhit = 0u;
                    if (zero_memo_get(w, zhit)) {
                        loc_zm_hits += 1ULL;
                        res_st = zhit;
                        break;
                    }
                    bool inv = (w < 0);
                    uint32_t aid = rw_abs_u32(w);
                    RwNodeSlot nd = ld_dag(aid);
                    if (nd.kind == RW_KIND_ID) { res_st = DAG_RID_ZERO; break; }
                    if (nd.kind == RW_KIND_ATOM) {
                        if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                        RtRecVal dummy{};
                        int32_t err = atomic_step(nd.atom_e(), inv, DAG_RID_ZERO, res_st, dummy);
                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                        break;
                    }
                    if (nd.kind == RW_KIND_POW1) {
                        if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                        if (nd.exp() > 9223372036854775807ULL) { flush_diags(); return RT_ERR_OVERFLOW; }
                        int64_t ks = static_cast<int64_t>(nd.exp());
                        RtRecVal dummy{};
                        int32_t err = pow1_step(inv ? -ks : ks, DAG_RID_ZERO, res_st, dummy);
                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                        break;
                    }
                    uint8_t z_at1_bit = inv ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1;
                    if ((nd.aff_flags & z_at1_bit) != 0u) {
                        int64_t d0 = 0LL, p0 = 0LL;
                        ld_aff(aid).z_aff_dir(inv, d0, p0);
                        if (p0 != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(1ULL, p0)) {
                            loc_aff_z += 1ULL;
                            uint64_t nc = 0ULL;
                            if (!rt_u64_add_i64_pos(1ULL, d0, nc)) { flush_diags(); return RT_ERR_OVERFLOW; }
                            int32_t err = mk_run(0u, nc, res_st);
                            if (err != RT_ERR_OK) { flush_diags(); return err; }
                            zero_memo_put(w, res_st);
                            break;
                        }
                    }
                    uint32_t rt_hd = RT_HEAD_EMPTY20;
                    if (rt_head_probe_zero(w, rt_hd, loc_fast_rej)) {
                        uint32_t rout = 0u;
                        int32_t rc = rt_lookup_zero_chain(rt_hd, rout);
                        if (rc < 0) { flush_diags(); return rc; }
                        if (rc > 0) {
                            loc_rt_hits += 1ULL;
                            loc_rt_zero_hits += 1ULL;
                            zero_memo_put(w, rout);
                            res_st = rout;
                            break;
                        }
                    }
                    loc_rt_misses += 1ULL;
                    loc_zero_misses += 1ULL;
                    if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                    if (sp + 2u > RT_EVAL_STK_CAP) { ctrl->diag_stk_ovf += 1ULL; flush_diags(); return RT_ERR_OVERFLOW; }
                    int32_t u_dir = inv ? -nd.v() : nd.u();
                    int32_t v_dir = inv ? -nd.u() : nd.v();
                    st_eframe(sp++, RtEvalFrame{RTF_STORE_ZERO, {0u, 0u, 0u}, w, 0u, 0u, 0u, 0u, {0u, 0u}});
                    st_eframe(sp++, RtEvalFrame{RTF_SECOND_FROM_ZERO, {0u, 0u, 0u}, v_dir, 0u, 0u, 0u, 0u, {0u, 0u}});
                    w = u_dir; // direct left-spine tail loop (ZERO stack store+load!)
                }
            } else if (run_mode == RTF_EVAL) {
                int32_t w = cur_w;
                uint32_t x = cur_x;
                bool have_rnx = false;
                uint32_t sx = 0u, xa = 0u;
                uint64_t fcx = 0ULL;
                while (true) {
                    loc_eval_calls += 1ULL;
                    if (w == RW_ID) { res_st = x; res_rec = RtRecVal::id_all(); break; }
                    bool inv = (w < 0);
                    uint32_t aid = rw_abs_u32(w);
                    RwNodeSlot nd = ld_dag(aid);
                    if (nd.kind == RW_KIND_ID) { res_st = x; res_rec = RtRecVal::id_all(); break; }
                    if (nd.kind == RW_KIND_ATOM) {
                        if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                        int32_t err = atomic_step(nd.atom_e(), inv, x, res_st, res_rec);
                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                        break;
                    }
                    if (nd.kind == RW_KIND_POW1) {
                        if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                        if (nd.exp() > 9223372036854775807ULL) { flush_diags(); return RT_ERR_OVERFLOW; }
                        int64_t ks = static_cast<int64_t>(nd.exp());
                        int32_t err = pow1_step(inv ? -ks : ks, x, res_st, res_rec);
                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                        break;
                    }
                    if (!have_rnx) {
                        DagRopeHead rnx = ld_rope_head(x);
                        sx = rnx.first_sym;
                        fcx = rnx.first_cnt;
                        xa = rnx.a;
                        have_rnx = true;
                    }
                    uint32_t mx = nd.max_idx;
                    if (sx > mx) {
                        loc_inv_skips += 1ULL;
                        res_st = x;
                        res_rec = RtRecVal{DAG_RID_EMPTY, DAG_RID_EMPTY, mx + 1u, DAG_SYM_INF};
                        break;
                    }
                    if (sx == mx && mx >= 1u) {
                        uint8_t top_bit = (fcx == 1ULL)
                            ? (inv ? RW_FLAG_TOP_NEG_AT1 : RW_FLAG_TOP_POS_AT1)
                            : (inv ? RW_FLAG_TOP_NEG_OK  : RW_FLAG_TOP_POS_OK);
                        if ((nd.aff_flags & top_bit) != 0u) {
                            int64_t dm = 0LL, pm = 0LL;
                            ld_aff(aid).top_aff_dir(inv, dm, pm);
                            if (pm != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(fcx, pm)) {
                                loc_aff_top += 1ULL;
                                int32_t err = shift_first_cnt(x, dm, res_st);
                                if (err != RT_ERR_OK) { flush_diags(); return err; }
                                if (pm == 0LL && dm >= 0LL) {
                                    uint32_t q = DAG_RID_EMPTY;
                                    if (dm > 0LL) {
                                        err = mk_run(mx, static_cast<uint64_t>(dm), q);
                                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    }
                                    res_rec = RtRecVal{DAG_RID_EMPTY, q, mx, mx};
                                } else {
                                    if (pm > 0LL) { flush_diags(); return RT_ERR_OVERFLOW; }
                                    uint64_t k = static_cast<uint64_t>(1LL - pm);
                                    uint64_t kd = 0ULL;
                                    if (!rt_u64_add_i64_pos(k, dm, kd)) { flush_diags(); return RT_ERR_OVERFLOW; }
                                    uint32_t p = 0u, q = 0u;
                                    err = mk_run(mx, k, p);
                                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    err = mk_run(mx, kd, q);
                                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    res_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
                                }
                                break;
                            }
                        }
                    } else if (sx == 0u) {
                        uint8_t z_bit = (fcx == 1ULL)
                            ? (inv ? RW_FLAG_Z_NEG_AT1 : RW_FLAG_Z_POS_AT1)
                            : (inv ? RW_FLAG_Z_NEG_OK  : RW_FLAG_Z_POS_OK);
                        if ((nd.aff_flags & z_bit) != 0u) {
                            int64_t d0 = 0LL, p0 = 0LL;
                            ld_aff(aid).z_aff_dir(inv, d0, p0);
                            if (p0 != RT_AFF_OVF_I64 && rt_u64_add_i64_ge1(fcx, p0)) {
                                loc_aff_z += 1ULL;
                                int32_t err = shift_first_cnt(x, d0, res_st);
                                if (err != RT_ERR_OK) { flush_diags(); return err; }
                                if (p0 == 0LL && d0 >= 0LL) {
                                    uint32_t q = DAG_RID_EMPTY;
                                    if (d0 > 0LL) {
                                        err = mk_run(0u, static_cast<uint64_t>(d0), q);
                                        if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    }
                                    res_rec = RtRecVal{DAG_RID_EMPTY, q, 0u, 0u};
                                } else {
                                    if (p0 > 0LL) { flush_diags(); return RT_ERR_OVERFLOW; }
                                    uint64_t k0 = static_cast<uint64_t>(1LL - p0);
                                    uint64_t k0d = 0ULL;
                                    if (!rt_u64_add_i64_pos(k0, d0, k0d)) { flush_diags(); return RT_ERR_OVERFLOW; }
                                    uint32_t p = 0u, q = 0u;
                                    err = mk_run(0u, k0, p);
                                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    err = mk_run(0u, k0d, q);
                                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                                    res_rec = RtRecVal{p, q, 0u, DAG_SYM_INF};
                                }
                                break;
                            }
                        }
                    }
                    uint32_t rt_hd = RT_HEAD_EMPTY20;
                    if (rt_head_probe_sym(w, sx, rt_hd, loc_fast_rej)) {
                        uint32_t rout = 0u;
                        RtRecVal hrec{};
                        int32_t rc = rt_lookup_shallow(rt_hd, x, sx, fcx, xa, rout, hrec);
                        if (rc < 0) { flush_diags(); return rc; }
                        if (rc > 0) {
                            loc_rt_hits += 1ULL;
                            res_st = rout;
                            res_rec = hrec;
                            break;
                        }
                    }
                    loc_rt_misses += 1ULL;
                    if (++ops > work_budget) { ctrl->diag_budget_hits += 1ULL; flush_diags(); return RT_ERR_BUDGET; }
                    if (sp + 2u > RT_EVAL_STK_CAP) { ctrl->diag_stk_ovf += 1ULL; flush_diags(); return RT_ERR_OVERFLOW; }
                    int32_t u_dir = inv ? -nd.v() : nd.u();
                    int32_t v_dir = inv ? -nd.u() : nd.v();
                    if constexpr (!SL) {
                        if (ctrl->v14_comb_jump_enabled != 0u && nd.w_len >= 12u &&
                            (u_dir == v_dir || (nd.w_len >= 48u && ctrl->diag_rt_max_w >= 6u))) {
                            uint32_t j_rid = 0u;
                            RtRecVal j_rec{};
                            int32_t jrc = try_eval_conj_pow_orbit(w, x, sp, work_budget, ops, j_rid, j_rec);
                            if (jrc < 0) { flush_diags(); return -jrc; }
                            if (jrc > 0) {
                                res_st = j_rid;
                                res_rec = j_rec;
                                break;
                            }
                        }
                    }
                    st_eframe(sp++, RtEvalFrame{RTF_MERGE, {0u, 0u, 0u}, w, DAG_RID_EMPTY, DAG_RID_EMPTY, 0u, DAG_SYM_INF, {0u, 0u}});
                    st_eframe(sp++, RtEvalFrame{RTF_SECOND, {0u, 0u, 0u}, v_dir, 0u, 0u, 0u, 0u, {0u, 0u}});
                    w = u_dir; // direct left-spine tail loop (reuses `sx/fcx/xa` in scalar regs!)
                }
            }

            // Pop continuation frames (`RTF_STORE_ZERO` / `RTF_MERGE` / `RTF_SECOND` / `RTF_SECOND_FROM_ZERO`)
            run_mode = 0xFFu;
            while (sp > 0u) {
                RtEvalFrame fr = ld_eframe(--sp);
                if (fr.kind == RTF_STORE_ZERO) {
                    zero_memo_put(fr.w, res_st);
                } else if (fr.kind == RTF_MERGE) {
                    RtRecVal r1{fr.p_or_x, fr.q, fr.lo, fr.hi};
                    RtRecVal comp{};
                    int32_t err = compose_rec(r1, res_rec, comp);
                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                    res_rec = comp;
                    err = rt_insert(fr.w, res_rec);
                    if (err != RT_ERR_OK) { flush_diags(); return err; }
                } else if (fr.kind == RTF_SECOND_FROM_ZERO) {
                    cur_w = fr.w;
                    cur_x = res_st;
                    run_mode = (res_st == DAG_RID_ZERO) ? RTF_EVAL_ZERO : RTF_EVAL;
                    break;
                } else if (fr.kind == RTF_SECOND) {
                    if (sp > 0u) patch_merge_frame(sp - 1u, res_rec);
                    cur_w = fr.w;
                    cur_x = res_st;
                    run_mode = RTF_EVAL;
                    break;
                }
            }
            if (run_mode == 0xFFu) break;
        }

        flush_diags();
        out_rid = res_st;
        out_ops = ops;
        return RT_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // 8. Fast `L1B k=1` Blind Cut Fallback (512-op budget)
    // -------------------------------------------------------------------------

    __host__ __device__ __forceinline__ static void step_k1_pos(uint32_t c, uint32_t h, uint32_t i, uint32_t& oc, uint32_t& oh) {
        if (c >= 2u) { oc = c - 1u; oh = h; }
        else if (c == 1u) { oc = 0u; oh = (h < i) ? h : i; }
        else { oc = 0u; oh = (h > i) ? h : i; }
    }

    __host__ __device__ __forceinline__ static void step_k1_neg(uint32_t c, uint32_t h, uint32_t i, uint32_t& oc, uint32_t& oh) {
        if (c >= 1u) { oc = (c == 0xFFFFFFFFu) ? 0xFFFFFFFFu : (c + 1u); oh = h; }
        else if (h < i) { oc = 1u; oh = h; }
        else { oc = 0u; oh = h; }
    }

    __host__ __device__ __forceinline__ static void step_k1_pow1(uint32_t c, uint32_t h, int64_t k, uint32_t& oc, uint32_t& oh) {
        if (k == 0LL) { oc = c; oh = h; return; }
        if (k < 0LL) {
            if (c >= 1u) {
                uint64_t ak = static_cast<uint64_t>(-k);
                uint64_t s = static_cast<uint64_t>(c) + ak;
                oc = (s > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(s);
                oh = h;
            } else { oc = 0u; oh = h; }
        } else {
            uint64_t m64 = static_cast<uint64_t>(k);
            uint32_t m = (m64 > 0xFFFFFFFFULL) ? 0xFFFFFFFFu : static_cast<uint32_t>(m64);
            if (c > m) { oc = c - m; oh = h; }
            else if (c >= 1u) { oc = 0u; oh = 1u; }
            else { oc = 0u; oh = (h > 1u) ? h : 1u; }
        }
    }

    __host__ __device__ IN4IN_NOINLINE int32_t eval_k1(
        int32_t wid, uint64_t work_budget, uint32_t& out_c, uint32_t& out_h, uint64_t& out_ops
    ) const {
        if (wid == RW_ID) { out_c = 1u; out_h = 0xFFFFFFFFu; out_ops = 0ULL; return RT_ERR_OK; }
        if (wid == RW_UNKNOWN || k1_memo == nullptr) return RT_ERR_OVERFLOW;
        K1EvalFrame* kstk = scratch->k1_stk;
        uint32_t sp = 0u;
        kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, wid, 1u, 0xFFFFFFFFu};
        uint32_t rc = 1u, rh = 0xFFFFFFFFu;
        uint64_t ops = 0ULL;
        uint32_t ep = ctrl->memo_epoch;
        uint32_t kmask = ctrl->k1_memo_mask;

        while (sp > 0u) {
            K1EvalFrame fr = ld_k1frame(--sp);
            if (fr.kind == K1FRAME_EVAL) {
                int32_t w = fr.w;
                uint32_t c = fr.c, h = fr.h;
                if (w == RW_ID) { rc = c; rh = h; continue; }
                RwNodeSlot node = ld_dag(rw_abs_u32(w));
                if (c == 0u && h > node.max_idx) { rc = 0u; rh = h; continue; }
                uint32_t bi = static_cast<uint32_t>(mix64(
                    (static_cast<uint64_t>(static_cast<uint32_t>(w)) * 0x9e3779b97f4a7c15ULL) ^
                    (static_cast<uint64_t>(c) << 32) ^ static_cast<uint64_t>(h)
                )) & kmask;
                GcK1MemoSlot sl = ld_k1(bi);
                if (sl.epoch == ep && sl.w == w && sl.in_c == c && sl.in_h == h) {
                    rc = sl.out_c; rh = sl.out_h; continue;
                }
                if (++ops > work_budget) return RT_ERR_BUDGET;
                bool inv = (w < 0);
                if (node.kind == RW_KIND_ATOM) {
                    uint32_t oc = 0u, oh = 0u;
                    if (inv) step_k1_neg(c, h, node.atom_e(), oc, oh);
                    else     step_k1_pos(c, h, node.atom_e(), oc, oh);
                    k1_memo[bi] = GcK1MemoSlot{ep, w, c, h, oc, oh, 0ULL};
                    rc = oc; rh = oh;
                } else if (node.kind == RW_KIND_POW1) {
                    if (node.exp() > 9223372036854775807ULL) return RT_ERR_OVERFLOW;
                    int64_t ks = static_cast<int64_t>(node.exp());
                    uint32_t oc = 0u, oh = 0u;
                    step_k1_pow1(c, h, inv ? -ks : ks, oc, oh);
                    k1_memo[bi] = GcK1MemoSlot{ep, w, c, h, oc, oh, 0ULL};
                    rc = oc; rh = oh;
                } else if (node.kind == RW_KIND_CAT) {
                    int32_t u = inv ? -node.v() : node.u();
                    int32_t v = inv ? -node.u() : node.v();
                    if (sp + 3u > RT_K1_STK_CAP) return RT_ERR_OVERFLOW;
                    kstk[sp++] = K1EvalFrame{K1FRAME_STORE, {0u, 0u, 0u}, w, c, h};
                    kstk[sp++] = K1EvalFrame{K1FRAME_SECOND, {0u, 0u, 0u}, v, 0u, 0u};
                    kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, u, c, h};
                } else {
                    rc = c; rh = h;
                }
            } else if (fr.kind == K1FRAME_SECOND) {
                kstk[sp++] = K1EvalFrame{K1FRAME_EVAL, {0u, 0u, 0u}, fr.w, rc, rh};
            } else if (fr.kind == K1FRAME_STORE) {
                uint32_t bi = static_cast<uint32_t>(mix64(
                    (static_cast<uint64_t>(static_cast<uint32_t>(fr.w)) * 0x9e3779b97f4a7c15ULL) ^
                    (static_cast<uint64_t>(fr.c) << 32) ^ static_cast<uint64_t>(fr.h)
                )) & kmask;
                k1_memo[bi] = GcK1MemoSlot{ep, fr.w, fr.c, fr.h, rc, rh, 0ULL};
            }
        }
        out_c = rc; out_h = rh; out_ops = ops;
        return RT_ERR_OK;
    }

    // -------------------------------------------------------------------------
    // 9. Flagship `v11` (`61C` Dual `lift_peel` + `61F` `rt_lookup_zero`) Pair Decider!
    // -------------------------------------------------------------------------

    // Pure read-only `O(1)` check: returns true iff `w([0]) == 0 :: out_inner([0])`!
    // Covers `-atom(e)` (`0 < e => (-a_e)([0]) = [0, 0]`) and `cat(wl, -atom(e))` with `e > max_idx(wl)`
    // (`dag_alloc_ln_addr` lift!). Soundness: `ptLt_append_left [0]` (`IterMycE1SideAClosure.lean`).
    __host__ __device__ __forceinline__ bool is_strict_lift_rw(
        int32_t w, RwNodeSlot nw, int32_t& out_inner
    ) const {
        if (w < 0 && nw.kind == RW_KIND_ATOM) {
            out_inner = RW_ID;
            return true;
        }
        if (nw.kind == RW_KIND_CAT) {
            int32_t wl = (w > 0) ? nw.u() : -nw.v();
            int32_t wr = (w > 0) ? nw.v() : -nw.u();
            if (wr < 0) {
                RwNodeSlot nwr = ld_dag(rw_abs_u32(wr));
                if (nwr.kind == RW_KIND_ATOM) {
                    uint32_t mx_wl = (wl == RW_ID) ? 0u : ld_dag(rw_abs_u32(wl)).max_idx;
                    if (nwr.atom_e() > mx_wl) {
                        out_inner = wl;
                        return true;
                    }
                }
            }
        }
        return false;
    }

    // Lock-free, read-only `O(1)` Sprint 61C dual `lift_peel` & right-suffix bijection cancellation!
    // Reads ONLY immutable `dag_nodes` -> 100% race-free across all 32 lanes BEFORE `rt_lock`!
    // Preserves exact 3-way `ValidStack` order `cmp_stacks((a;w)([0]), b([0]))`:
    //   - `ar == br` (same trailing Thompson-F bijection): `(al;ar)([0]) cmp (bl;ar)([0]) <=> al([0]) cmp bl([0])`
    //   - Dual strict `lift` (`ea != eb` allowed!): `(0 :: a_inn([0])) cmp (0 :: b_inn([0])) <=> a_inn([0]) cmp b_inn([0])`
    //   - Root-vs-lift: `0 :: u([0]) > [0]` (`GC_ORD_GREATER`), `[0] < 0 :: v([0])` (`GC_ORD_LESS`).
    __host__ __device__ IN4IN_NOINLINE int8_t peel_pair_rw(
        int32_t& a, int32_t& w, int32_t& b, bool& out_peeled
    ) const {
        out_peeled = false;
        if (a == RW_ID && w != RW_ID) {
            a = w;
            w = RW_ID;
            out_peeled = true;
        }
        for (int p = 0; p < 8 && w != RW_ID; ++p) {
            if (b == w) {
                w = RW_ID;
                b = RW_ID;
                out_peeled = true;
                break;
            }
            if (b == RW_ID) break;
            RwNodeSlot nb = ld_dag(rw_abs_u32(b));
            if (nb.kind != RW_KIND_CAT) break;
            int32_t bl = (b > 0) ? nb.u() : -nb.v();
            int32_t br = (b > 0) ? nb.v() : -nb.u();
            if (br == w) {
                w = RW_ID;
                b = bl;
                out_peeled = true;
                break;
            }
            RwNodeSlot nw = ld_dag(rw_abs_u32(w));
            if (nw.kind == RW_KIND_CAT) {
                int32_t wl = (w > 0) ? nw.u() : -nw.v();
                int32_t wr = (w > 0) ? nw.v() : -nw.u();
                if (br == wr) {
                    w = wl;
                    b = bl;
                    out_peeled = true;
                    continue;
                }
            }
            break;
        }
        if (w == RW_ID) {
            for (int p = 0; p < 16; ++p) {
                if (a == b) return GC_ORD_EQUAL;
                if (a == RW_ID || b == RW_ID) break;
                RwNodeSlot na = ld_dag(rw_abs_u32(a));
                RwNodeSlot nb = ld_dag(rw_abs_u32(b));
                bool a_cat = (na.kind == RW_KIND_CAT);
                bool b_cat = (nb.kind == RW_KIND_CAT);
                int32_t al = RW_ID, ar = RW_ID, bl = RW_ID, br = RW_ID;
                if (a_cat) {
                    al = (a > 0) ? na.u() : -na.v();
                    ar = (a > 0) ? na.v() : -na.u();
                }
                if (b_cat) {
                    bl = (b > 0) ? nb.u() : -nb.v();
                    br = (b > 0) ? nb.v() : -nb.u();
                }
                if (a_cat && b_cat && ar == br) {
                    a = al;
                    b = bl;
                    out_peeled = true;
                    continue;
                }
                // Sprint 64F (63F v0.8.9): register-only `ar < 0 && br < 0` pre-filter (zero extra loads on non-lifted pairs!)
                bool a_cand = a_cat ? (ar < 0) : (a < 0 && na.kind == RW_KIND_ATOM);
                bool b_cand = b_cat ? (br < 0) : (b < 0 && nb.kind == RW_KIND_ATOM);
                if (!a_cand || !b_cand) break;
                int32_t a_inn = RW_ID, b_inn = RW_ID;
                bool a_lift = !a_cat;
                if (a_cat) {
                    RwNodeSlot nar = ld_dag(rw_abs_u32(ar));
                    if (nar.kind == RW_KIND_ATOM) {
                        uint32_t mx_al = (al == RW_ID) ? 0u : ld_dag(rw_abs_u32(al)).max_idx;
                        if (nar.atom_e() > mx_al) { a_inn = al; a_lift = true; }
                    }
                }
                if (!a_lift) break;
                bool b_lift = !b_cat;
                if (b_cat) {
                    RwNodeSlot nbr = ld_dag(rw_abs_u32(br));
                    if (nbr.kind == RW_KIND_ATOM) {
                        uint32_t mx_bl = (bl == RW_ID) ? 0u : ld_dag(rw_abs_u32(bl)).max_idx;
                        if (nbr.atom_e() > mx_bl) { b_inn = bl; b_lift = true; }
                    }
                }
                if (!b_lift) break;
                a = a_inn;
                b = b_inn;
                out_peeled = true;
            }
            if (a == b) return GC_ORD_EQUAL;
            if (b == RW_ID && a != RW_ID) {
                int32_t dummy = RW_ID;
                if (is_strict_lift_rw(a, ld_dag(rw_abs_u32(a)), dummy)) {
                    out_peeled = true;
                    return GC_ORD_GREATER;
                }
            } else if (a == RW_ID && b != RW_ID) {
                int32_t dummy = RW_ID;
                if (is_strict_lift_rw(b, ld_dag(rw_abs_u32(b)), dummy)) {
                    out_peeled = true;
                    return GC_ORD_LESS;
                }
            }
        }
        return GC_ORD_UNKNOWN;
    }

    // Must be called under `ctrl->rt_lock` (or single-threaded on host)!
    // Receives already-peeled `(a_traj, w_ab, b_traj)` + `already_peeled` flag (disables raw `p_ja_seed` reuse when peeled!).
    __host__ __device__ IN4IN_NOINLINE int8_t decide_pair_ord_peeled(
        int32_t a_traj, int32_t w_ab, int32_t b_traj, bool already_peeled, bool verify_both_sides,
        uint64_t& out_ops, uint32_t& out_g, int32_t& out_p_ja_rw_seed
    ) const {
        out_ops = 0ULL;
        out_g = 0u;
        out_p_ja_rw_seed = RW_UNKNOWN;

        if (a_traj == RW_UNKNOWN || w_ab == RW_UNKNOWN || b_traj == RW_UNKNOWN || ctrl == nullptr) {
            if (ctrl != nullptr) ctrl->diag_unknown_rw += 1ULL;
            return GC_ORD_UNKNOWN;
        }
        if (already_peeled) ctrl->diag_lift_peels += 1ULL;
        if (w_ab == RW_ID && a_traj == b_traj) {
            out_g = 1u;
            return GC_ORD_EQUAL;
        }
        if (ctrl->saturated != 0u) return GC_ORD_UNKNOWN;

        // v0.9/v12 Direct `zero_eval_memo` O(1) fast-path when `w_ab == RW_ID` (with 1-load `first_sym` fast COMM!):
        bool pre_ha = false, pre_hb = false;
        uint32_t pre_za = DAG_RID_EMPTY, pre_zb = DAG_RID_EMPTY;
        if (w_ab == RW_ID && !verify_both_sides) {
            pre_ha = (a_traj == RW_ID) ? (pre_za = DAG_RID_ZERO, true) : zero_memo_get(a_traj, pre_za);
            pre_hb = (b_traj == RW_ID) ? (pre_zb = DAG_RID_ZERO, true) : zero_memo_get(b_traj, pre_zb);
            if (pre_ha && pre_hb) {
                uint64_t zm_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                ctrl->diag_zero_memo_hits += zm_ops;
                ctrl->total_ops += zm_ops;
                if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) {
                    mark_saturated();
                }
                if (pre_za == pre_zb) {
                    ctrl->diag_rope_hits += 1ULL;
                    out_ops = zm_ops;
                    out_g = 1u;
                    return GC_ORD_EQUAL;
                }
                if (pre_za != DAG_RID_EMPTY && pre_zb != DAG_RID_EMPTY) {
                    uint32_t fsa = ld_rope_first_sym(pre_za);
                    uint32_t fsb = ld_rope_first_sym(pre_zb);
                    if (fsa != fsb) {
                        int8_t ord = gc_cmp_u32(fsb, fsa);
                        ctrl->diag_rope_hits += 1ULL;
                        if (!already_peeled) out_p_ja_rw_seed = a_traj;
                        out_ops = zm_ops;
                        out_g = 1u;
                        return ord;
                    }
                }
                int8_t ord = GC_ORD_UNKNOWN;
                int32_t cerr = cmp_stacks(pre_za, pre_zb, ord);
                if (cerr == RT_ERR_OK && ord != GC_ORD_UNKNOWN) {
                    ctrl->diag_rope_hits += 1ULL;
                    if (!already_peeled && ord != GC_ORD_EQUAL && pre_za != DAG_RID_EMPTY) {
                        out_p_ja_rw_seed = a_traj;
                    }
                    out_ops = zm_ops;
                    out_g = 1u;
                    return ord;
                }
            }
        }

        uint64_t total_ops = 0ULL;
        bool has_ja = false;
        uint32_t rid_ja = DAG_RID_EMPTY;

        for (int attempt = 0; attempt < 2; ++attempt) {
            bool pool_full = false;
            has_ja = false;
            rid_ja = DAG_RID_EMPTY;
            if (attempt == 0 && pre_ha) {
                rid_ja = pre_za;
                has_ja = true;
                if (a_traj != RW_ID) {
                    total_ops += 1ULL;
                    ctrl->diag_zero_memo_hits += 1ULL;
                }
            } else {
                uint32_t rid_a = DAG_RID_EMPTY;
                uint64_t op1 = 0ULL;
                int32_t e1 = eval_at(a_traj, DAG_RID_ZERO, GC_DEFAULT_BUDGET, rid_a, op1);
                if (e1 == RT_ERR_OK) {
                    total_ops += op1;
                    if (w_ab == RW_ID) {
                        rid_ja = rid_a; has_ja = true;
                    } else {
                        uint64_t op2 = 0ULL;
                        int32_t e2 = eval_at(w_ab, rid_a, GC_DEFAULT_BUDGET, rid_ja, op2);
                        if (e2 == RT_ERR_OK) {
                            total_ops += op2;
                            has_ja = true;
                        } else if (e2 == RT_ERR_POOL_FULL) {
                            pool_full = true;
                        } else if (e2 == RT_ERR_BUDGET) {
                            total_ops += GC_DEFAULT_BUDGET;
                            ctrl->budget_fails += 1u;
                            if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
                        }
                    }
                } else if (e1 == RT_ERR_POOL_FULL) {
                    pool_full = true;
                } else if (e1 == RT_ERR_BUDGET) {
                    total_ops += GC_DEFAULT_BUDGET;
                    ctrl->budget_fails += 1u;
                    if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
                }
            }

            if (pool_full) {
                if (ctrl->soft_clears < RT_MAX_SOFT_CLEARS) {
                    soft_clear_pools();
                    ctrl->soft_clears += 1u;
                    continue;
                }
                mark_saturated();
                break;
            }

            bool has_b = false;
            uint32_t rid_b = DAG_RID_EMPTY;
            if (ctrl->saturated == 0u) {
                if (attempt == 0 && pre_hb) {
                    rid_b = pre_zb;
                    has_b = true;
                    if (b_traj != RW_ID) {
                        total_ops += 1ULL;
                        ctrl->diag_zero_memo_hits += 1ULL;
                    }
                } else {
                    uint64_t op3 = 0ULL;
                    int32_t e3 = eval_at(b_traj, DAG_RID_ZERO, GC_DEFAULT_BUDGET, rid_b, op3);
                    if (e3 == RT_ERR_OK) {
                        total_ops += op3;
                        has_b = true;
                    } else if (e3 == RT_ERR_POOL_FULL) {
                        pool_full = true;
                    } else if (e3 == RT_ERR_BUDGET) {
                        total_ops += GC_DEFAULT_BUDGET;
                        ctrl->budget_fails += 1u;
                        if (ctrl->budget_fails >= GC_MAX_BUDGET_FAILS) mark_saturated();
                    }
                }
            }

            if (pool_full) {
                if (ctrl->soft_clears < RT_MAX_SOFT_CLEARS) {
                    soft_clear_pools();
                    ctrl->soft_clears += 1u;
                    continue;
                }
                mark_saturated();
                break;
            }

            ctrl->total_ops += total_ops;
            if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) {
                mark_saturated();
            }

            if (has_ja && has_b) {
                uint8_t h1 = ld_rope_lkh(rid_ja).height();
                uint8_t h2 = ld_rope_lkh(rid_b).height();
                uint32_t peak_h = (h1 >= h2) ? h1 : h2;
                int8_t ord = GC_ORD_UNKNOWN;
                int32_t cerr = cmp_stacks(rid_ja, rid_b, ord);
                if (cerr == RT_ERR_OK && ord != GC_ORD_UNKNOWN) {
                    if (verify_both_sides) {
                        int8_t rev = GC_ORD_UNKNOWN;
                        int32_t rerr = cmp_stacks(rid_b, rid_ja, rev);
                        if (rerr != RT_ERR_OK || rev != -ord) {
                            ctrl->audit_mismatches += 1ULL;
                        }
                    }
                    ctrl->diag_rope_hits += 1ULL;
                    if (!already_peeled && ord != GC_ORD_EQUAL && rid_ja != DAG_RID_EMPTY) {
                        int32_t p_ja_seed = dag_cat(a_traj, w_ab);
                        out_p_ja_rw_seed = p_ja_seed;
                        zero_memo_put(p_ja_seed, rid_ja);
                    }
                    out_ops = total_ops;
                    out_g = (peak_h >= 1u) ? peak_h : 1u;
                    return ord;
                }
            }
            break;
        }

        // Fast L1B k=1 blind cut fallback (512-op budget)
        ctrl->diag_trunc_ambig += 1ULL;
        out_ops = total_ops;
        if (ctrl->saturated != 0u) return GC_ORD_UNKNOWN;

        int32_t t1 = dag_cat(a_traj, w_ab);
        if (!already_peeled && has_ja && rid_ja != DAG_RID_EMPTY) {
            out_p_ja_rw_seed = t1;
            zero_memo_put(t1, rid_ja);
        }
        int32_t z = dag_cat(t1, rw_inv(b_traj));
        uint32_t cf = 0u, hf = 0u, cb = 0u, hb = 0u;
        uint64_t opf = 0ULL, opb = 0ULL;
        bool okf = (eval_k1(z, 512ULL, cf, hf, opf) == RT_ERR_OK);
        bool okb = (eval_k1(rw_inv(z), 512ULL, cb, hb, opb) == RT_ERR_OK);
        if (okf) {
            total_ops += opf;
            if (cf >= 2u || (cf == 1u && hf < 0xFFFFFFFFu)) {
                out_ops = total_ops; out_g = 1u; return GC_ORD_GREATER;
            }
        }
        if (okb) {
            total_ops += opb;
            if (cb >= 2u || (cb == 1u && hb < 0xFFFFFFFFu)) {
                out_ops = total_ops; out_g = 1u; return GC_ORD_LESS;
            }
        }
        if (okf && okb && cf >= 1u && cb >= 1u) {
            out_ops = total_ops; out_g = 1u; return GC_ORD_EQUAL;
        }
        out_ops = total_ops;
        return GC_ORD_UNKNOWN;
    }

    __host__ __device__ __forceinline__ int8_t decide_pair_ord(
        int32_t a_traj, int32_t w_ab, int32_t b_traj, bool verify_both_sides,
        uint64_t& out_ops, uint32_t& out_g, int32_t& out_p_ja_rw_seed
    ) const {
        if (a_traj == RW_UNKNOWN || w_ab == RW_UNKNOWN || b_traj == RW_UNKNOWN || ctrl == nullptr) {
            out_ops = 0ULL; out_g = 0u; out_p_ja_rw_seed = RW_UNKNOWN;
            if (ctrl != nullptr) ctrl->diag_unknown_rw += 1ULL;
            return GC_ORD_UNKNOWN;
        }
        if (w_ab == RW_ID && a_traj == b_traj) {
            out_ops = 0ULL; out_g = 1u; out_p_ja_rw_seed = RW_UNKNOWN;
            return GC_ORD_EQUAL;
        }
        // Sprint 64F (63F v0.8.9): probe `zero_eval_memo` BEFORE `peel_pair_rw` once populated!
        if (ctrl->has_zero_memo != 0u && w_ab == RW_ID && !verify_both_sides && ctrl->saturated == 0u) {
            uint32_t za = DAG_RID_EMPTY, zb = DAG_RID_EMPTY;
            bool ha = (a_traj == RW_ID) ? (za = DAG_RID_ZERO, true) : zero_memo_get(a_traj, za);
            bool hb = (b_traj == RW_ID) ? (zb = DAG_RID_ZERO, true) : zero_memo_get(b_traj, zb);
            if (ha && hb) {
                uint64_t zm_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                if (za == zb) {
                    ctrl->diag_zero_memo_hits += zm_ops;
                    ctrl->total_ops += zm_ops;
                    if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) mark_saturated();
                    ctrl->diag_rope_hits += 1ULL;
                    out_ops = zm_ops; out_g = 1u; out_p_ja_rw_seed = RW_UNKNOWN;
                    return GC_ORD_EQUAL;
                }
                if (za != DAG_RID_EMPTY && zb != DAG_RID_EMPTY) {
                    uint32_t fsa = ld_rope_first_sym(za);
                    uint32_t fsb = ld_rope_first_sym(zb);
                    if (fsa != fsb) {
                        ctrl->diag_zero_memo_hits += zm_ops;
                        ctrl->total_ops += zm_ops;
                        if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) mark_saturated();
                        ctrl->diag_rope_hits += 1ULL;
                        out_ops = zm_ops; out_g = 1u; out_p_ja_rw_seed = a_traj;
                        return gc_cmp_u32(fsb, fsa);
                    }
                }
            }
        }
        bool peeled = false;
        int8_t pord = peel_pair_rw(a_traj, w_ab, b_traj, peeled);
        if (pord != GC_ORD_UNKNOWN) {
            if (peeled) ctrl->diag_lift_peels += 1ULL;
            out_ops = 0ULL;
            out_g = peeled ? (1u | 0x80000000u) : 1u;
            out_p_ja_rw_seed = RW_UNKNOWN;
            return pord;
        }
        int8_t ord = decide_pair_ord_peeled(a_traj, w_ab, b_traj, peeled, verify_both_sides,
                                            out_ops, out_g, out_p_ja_rw_seed);
        if (peeled) out_g |= 0x80000000u;
        return ord;
    }

    // -------------------------------------------------------------------------
    // Warp-Safe Entry Point for `decide_pair_ord` from Parallel Phase-B Lanes!
    // Sprint 64F (`v12`, porting `63F` v0.8.9 + 32-lane cooperative pre-filtering):
    //   1. 1-Lane Path:
    //      - If `has_zero_memo == 0` (`Omega(100k)`): lock-free `peel_pair_rw` BEFORE `rt_lock`!
    //      - Once `has_zero_memo != 0`: `zero_eval_memo` FIRST (retiring `za == zb` & `fsa != fsb`),
    //        calling `peel_pair_rw` only on misses!
    //   2. Multi-Lane Converged Warp Path (`Tower1`!):
    //      - Pass 1 (32-lane parallel): `a_traj == b_traj` + `zero_eval_memo` retiring BOTH
    //        `za == zb` (ANN) AND `fsa != fsb` (COMM)!
    //      - Pass 2 (32-lane parallel): read-only `peel_pair_rw` + peeled `zero_eval_memo` re-probe!
    //      - Pass 3 (serialized): ONLY remaining true misses call `decide_pair_ord_peeled`!
    // -------------------------------------------------------------------------
    __host__ __device__ IN4IN_NOINLINE int8_t decide_pair_ord_locked(
        int32_t a_traj, int32_t w_ab, int32_t b_traj, bool verify_both_sides,
        uint64_t& out_ops, uint32_t& out_g, int32_t& out_p_ja_rw_seed
    ) const {
        if (ctrl == nullptr) {
            out_ops = 0ULL; out_g = 0u; out_p_ja_rw_seed = RW_UNKNOWN;
            return GC_ORD_UNKNOWN;
        }
        if constexpr (SL) {
            return decide_pair_ord(a_traj, w_ab, b_traj, verify_both_sides,
                                   out_ops, out_g, out_p_ja_rw_seed);
        } else {
        int8_t ord = GC_ORD_UNKNOWN;
#ifdef __CUDA_ARCH__
        uint32_t active = __activemask();
        if ((active & (active - 1u)) == 0u) {
            if (w_ab == RW_ID && a_traj == b_traj && a_traj != RW_UNKNOWN) {
                out_ops = 0ULL; out_g = 1u; out_p_ja_rw_seed = RW_UNKNOWN;
                return GC_ORD_EQUAL;
            }
            bool peeled = false;
            bool pre_peeled = false;
            if (gc_ld_rlx_cta_u32(&ctrl->has_zero_memo) == 0u &&
                a_traj != RW_UNKNOWN && w_ab != RW_UNKNOWN && b_traj != RW_UNKNOWN) {
                pre_peeled = true;
                int8_t pord = peel_pair_rw(a_traj, w_ab, b_traj, peeled);
                if (pord != GC_ORD_UNKNOWN) {
                    out_ops = 0ULL;
                    out_g = peeled ? (1u | 0x80000000u) : 1u;
                    out_p_ja_rw_seed = RW_UNKNOWN;
                    return pord;
                }
            }
            bool done = false;
            uint32_t ns = 128u;
            while (!done) {
                if (gc_ld_rlx_cta_u32(&ctrl->rt_lock) == 0u &&
                    gc_cas_cta_u32(&ctrl->rt_lock, 0u, 1u) == 0u) {
                    gc_fence_cta();
                    if (pre_peeled) {
                        ord = decide_pair_ord_peeled(a_traj, w_ab, b_traj, peeled, verify_both_sides,
                                                     out_ops, out_g, out_p_ja_rw_seed);
                        if (peeled) out_g |= 0x80000000u;
                    } else {
                        ord = decide_pair_ord(a_traj, w_ab, b_traj, verify_both_sides,
                                              out_ops, out_g, out_p_ja_rw_seed);
                    }
                    gc_st_rel_cta_u32(&ctrl->rt_lock, 0u);
                    done = true;
                } else {
                    __nanosleep(ns);
                    if (ns < 16384u) ns <<= 1;
                }
            }
        } else {
            uint32_t lane = threadIdx.x & 31u;
            uint32_t leader = static_cast<uint32_t>(__ffs(active) - 1);
            if (lane == leader) {
                uint32_t ns = 128u;
                while (gc_ld_rlx_cta_u32(&ctrl->rt_lock) != 0u ||
                       gc_cas_cta_u32(&ctrl->rt_lock, 0u, 1u) != 0u) {
                    __nanosleep(ns);
                    if (ns < 16384u) ns <<= 1;
                }
                gc_fence_cta();
            }
            __syncwarp(active);

            // Pass 1 (32-lane parallel): `a_traj == b_traj` + `zero_eval_memo` retiring BOTH `za == zb` AND `fsa != fsb`!
            bool done = false;
            bool fast_zm = false;
            if (w_ab == RW_ID && a_traj != RW_UNKNOWN && b_traj != RW_UNKNOWN) {
                if (a_traj == b_traj) {
                    ord = GC_ORD_EQUAL;
                    out_ops = 0ULL;
                    out_g = 1u;
                    out_p_ja_rw_seed = RW_UNKNOWN;
                    done = true;
                } else if (!verify_both_sides && ctrl->saturated == 0u) {
                    uint32_t za = DAG_RID_EMPTY, zb = DAG_RID_EMPTY;
                    bool ha = (a_traj == RW_ID) ? (za = DAG_RID_ZERO, true) : zero_memo_get(a_traj, za);
                    bool hb = (b_traj == RW_ID) ? (zb = DAG_RID_ZERO, true) : zero_memo_get(b_traj, zb);
                    if (ha && hb) {
                        if (za == zb) {
                            ord = GC_ORD_EQUAL;
                            out_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                            out_g = 1u;
                            out_p_ja_rw_seed = RW_UNKNOWN;
                            done = true;
                            fast_zm = true;
                        } else if (za != DAG_RID_EMPTY && zb != DAG_RID_EMPTY) {
                            uint32_t fsa = ld_rope_first_sym(za);
                            uint32_t fsb = ld_rope_first_sym(zb);
                            if (fsa != fsb) {
                                ord = gc_cmp_u32(fsb, fsa);
                                out_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                                out_g = 1u;
                                out_p_ja_rw_seed = a_traj;
                                done = true;
                                fast_zm = true;
                            }
                        }
                    }
                }
            }

            uint32_t fmask = __ballot_sync(active, fast_zm);
            if (fmask != 0u) {
                uint32_t zma = __ballot_sync(active, fast_zm && (a_traj != RW_ID));
                uint32_t zmb = __ballot_sync(active, fast_zm && (b_traj != RW_ID));
                if (lane == leader) {
                    uint64_t f_hits = static_cast<uint64_t>(__popc(fmask));
                    uint64_t f_zops = static_cast<uint64_t>(__popc(zma) + __popc(zmb));
                    ctrl->diag_rope_hits += f_hits;
                    ctrl->diag_zero_memo_hits += f_zops;
                    ctrl->total_ops += f_zops;
                    if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) {
                        mark_saturated();
                    }
                }
            }

            // Pass 2 (32-lane parallel read-only): `peel_pair_rw` + peeled `zero_eval_memo` re-probe!
            uint32_t todo = __ballot_sync(active, !done);
            bool lane_peeled = false;
            bool fast_peel_ret = false;
            bool fast_pzm = false;
            if (todo != 0u) {
                if (!done && a_traj != RW_UNKNOWN && w_ab != RW_UNKNOWN && b_traj != RW_UNKNOWN) {
                    int8_t pord = peel_pair_rw(a_traj, w_ab, b_traj, lane_peeled);
                    if (pord != GC_ORD_UNKNOWN) {
                        ord = pord;
                        out_ops = 0ULL;
                        out_g = lane_peeled ? (1u | 0x80000000u) : 1u;
                        out_p_ja_rw_seed = RW_UNKNOWN;
                        done = true;
                        fast_peel_ret = lane_peeled;
                    } else if (lane_peeled && w_ab == RW_ID && !verify_both_sides && ctrl->saturated == 0u) {
                        uint32_t za = DAG_RID_EMPTY, zb = DAG_RID_EMPTY;
                        bool ha = (a_traj == RW_ID) ? (za = DAG_RID_ZERO, true) : zero_memo_get(a_traj, za);
                        bool hb = (b_traj == RW_ID) ? (zb = DAG_RID_ZERO, true) : zero_memo_get(b_traj, zb);
                        if (ha && hb) {
                            if (za == zb) {
                                ord = GC_ORD_EQUAL;
                                out_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                                out_g = 1u | 0x80000000u;
                                out_p_ja_rw_seed = RW_UNKNOWN;
                                done = true;
                                fast_peel_ret = true;
                                fast_pzm = true;
                            } else if (za != DAG_RID_EMPTY && zb != DAG_RID_EMPTY) {
                                uint32_t fsa = ld_rope_first_sym(za);
                                uint32_t fsb = ld_rope_first_sym(zb);
                                if (fsa != fsb) {
                                    ord = gc_cmp_u32(fsb, fsa);
                                    out_ops = (a_traj != RW_ID ? 1ULL : 0ULL) + (b_traj != RW_ID ? 1ULL : 0ULL);
                                    out_g = 1u | 0x80000000u;
                                    out_p_ja_rw_seed = RW_UNKNOWN;
                                    done = true;
                                    fast_peel_ret = true;
                                    fast_pzm = true;
                                }
                            }
                        }
                    }
                }
                uint32_t pmask = __ballot_sync(active, fast_peel_ret);
                uint32_t pzmask = __ballot_sync(active, fast_pzm);
                if (pmask != 0u || pzmask != 0u) {
                    uint32_t pzma = __ballot_sync(active, fast_pzm && (a_traj != RW_ID));
                    uint32_t pzmb = __ballot_sync(active, fast_pzm && (b_traj != RW_ID));
                    if (lane == leader) {
                        if (pmask != 0u) ctrl->diag_lift_peels += static_cast<uint64_t>(__popc(pmask));
                        if (pzmask != 0u) {
                            uint64_t p_hits = static_cast<uint64_t>(__popc(pzmask));
                            uint64_t p_zops = static_cast<uint64_t>(__popc(pzma) + __popc(pzmb));
                            ctrl->diag_rope_hits += p_hits;
                            ctrl->diag_zero_memo_hits += p_zops;
                            ctrl->total_ops += p_zops;
                            if (ctrl->max_total_ops > 0ULL && ctrl->total_ops >= ctrl->max_total_ops) {
                                mark_saturated();
                            }
                        }
                    }
                }
                todo = __ballot_sync(active, !done);
            }

            // Pass 3 (serialized): ONLY remaining true misses enter `decide_pair_ord_peeled`!
            if (todo != 0u) {
                __syncwarp(active);
                for (uint32_t rem = todo; rem != 0u; rem &= (rem - 1u)) {
                    uint32_t tlane = static_cast<uint32_t>(__ffs(rem) - 1);
                    if (lane == tlane) {
                        ord = decide_pair_ord_peeled(a_traj, w_ab, b_traj, lane_peeled, verify_both_sides,
                                                     out_ops, out_g, out_p_ja_rw_seed);
                        if (lane_peeled) out_g |= 0x80000000u;
                    }
                    __syncwarp(active);
                }
            }
            if (lane == leader) {
                gc_st_rel_cta_u32(&ctrl->rt_lock, 0u);
            }
            __syncwarp(active);
        }
#else
        ord = decide_pair_ord(a_traj, w_ab, b_traj, verify_both_sides,
                              out_ops, out_g, out_p_ja_rw_seed);
#endif
        return ord;
        }
    }
};

using RtDagView = RtDagViewT<false>;

} // namespace in4in
