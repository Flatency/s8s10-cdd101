// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 29 Track 29J
// `in4in_biglimb.cuh`: Portable 1024-Bit Zero-Heap `FlatLen`/`FlatOff`,
//                      Karp-Rabin Modular Arithmetic, and Device `BigLimbSlab`
//
// Zero dynamic malloc, zero recursion, zero `__uint128_t` (MSVC + CUDA clean).
// =============================================================================
#pragma once

#include "in4in_abi.cuh"
#ifdef _MSC_VER
#include <intrin.h>
#endif

namespace in4in {

static constexpr uint64_t KR_P1 = (1ULL << 61) - 1ULL;
static constexpr uint64_t KR_P2 = 1000000000000000003ULL;
static constexpr uint64_t KR_B1 = 1315423911ULL;
static constexpr uint64_t KR_B2 = 2654435761ULL;

static constexpr uint32_t FLAT_MAX_LIMBS = 16u; // 16 * 64 = 1024 bits (> 1.79e308)

// =============================================================================
// Portable 128-bit Multiplication & Division Primitives (CUDA PTX + MSVC x64)
// =============================================================================

__host__ __device__ __forceinline__ void mul64_128(uint64_t a, uint64_t b, uint64_t& hi, uint64_t& lo) {
#ifdef __CUDA_ARCH__
    lo = a * b;
    hi = __umul64hi(a, b);
#elif defined(_MSC_VER)
    lo = _umul128(a, b, &hi);
#else
    unsigned __int128 p = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    lo = static_cast<uint64_t>(p);
    hi = static_cast<uint64_t>(p >> 64);
#endif
}

// Compute ((hi << 64) | lo) / d and remainder, assuming hi < d and d > 0.
__host__ __device__ __forceinline__ void divmod128_by_64(
    uint64_t hi, uint64_t lo, uint64_t d, uint64_t& q_out, uint64_t& r_out
) {
    if (hi == 0ULL) {
        q_out = lo / d;
        r_out = lo % d;
        return;
    }
    uint64_t rem = hi;
    uint64_t quot = 0ULL;
    for (int i = 63; i >= 0; --i) {
        uint64_t bit = (lo >> i) & 1ULL;
        bool overflow = (rem >> 63) != 0ULL;
        rem = (rem << 1) | bit;
        if (overflow || rem >= d) {
            rem -= d;
            quot |= (1ULL << i);
        }
    }
    q_out = quot;
    r_out = rem;
}

__host__ __device__ __forceinline__ uint64_t add_mod_p1(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s >= KR_P1) ? (s - KR_P1) : s;
}

__host__ __device__ __forceinline__ uint64_t mod_p1_128(uint64_t hi, uint64_t lo) {
    // P1 = 2^61 - 1, so 2^64 = 8 mod P1.
    // (hi * 2^64 + lo) = (lo & P1) + (lo >> 61) + (hi << 3) ... reduce carefully:
    uint64_t r0 = lo & KR_P1;
    uint64_t r1 = (lo >> 61) | ((hi & ((1ULL << 58) - 1ULL)) << 3);
    uint64_t r2 = hi >> 58;
    uint64_t s = r0 + r1 + r2;
    s = (s & KR_P1) + (s >> 61);
    s = (s & KR_P1) + (s >> 61);
    return (s >= KR_P1) ? (s - KR_P1) : s;
}

__host__ __device__ __forceinline__ uint64_t mul_mod_p1(uint64_t a, uint64_t b) {
    uint64_t hi = 0ULL, lo = 0ULL;
    mul64_128(a, b, hi, lo);
    return mod_p1_128(hi, lo);
}

__host__ __device__ __forceinline__ uint64_t add_mod_p2(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return (s >= KR_P2) ? (s - KR_P2) : s;
}

__host__ __device__ __forceinline__ uint64_t mul_mod_p2(uint64_t a, uint64_t b) {
    uint64_t hi = 0ULL, lo = 0ULL;
    mul64_128(a, b, hi, lo);
    if (hi >= KR_P2) hi %= KR_P2;
    uint64_t q = 0ULL, r = 0ULL;
    divmod128_by_64(hi, lo, KR_P2, q, r);
    return r;
}

// =============================================================================
// 1024-Bit Zero-Heap Stack-Allocated Unsigned `FlatLen`
// =============================================================================

struct FlatLen {
    uint32_t len;
    uint64_t limbs[FLAT_MAX_LIMBS];

    __host__ __device__ __forceinline__ static FlatLen zero() {
        FlatLen r{};
        r.len = 0u;
        return r;
    }

    __host__ __device__ __forceinline__ static FlatLen one() {
        FlatLen r{};
        r.len = 1u;
        r.limbs[0] = 1ULL;
        return r;
    }

    __host__ __device__ __forceinline__ static FlatLen from_u64(uint64_t v) {
        FlatLen r{};
        if (v != 0ULL) {
            r.len = 1u;
            r.limbs[0] = v;
        }
        return r;
    }

    __host__ __device__ __forceinline__ static FlatLen from_u128_parts(uint64_t lo, uint64_t hi) {
        FlatLen r{};
        if (hi != 0ULL) {
            r.len = 2u;
            r.limbs[0] = lo;
            r.limbs[1] = hi;
        } else if (lo != 0ULL) {
            r.len = 1u;
            r.limbs[0] = lo;
        }
        return r;
    }

    __host__ __device__ __forceinline__ bool is_zero() const { return len == 0u; }
    __host__ __device__ __forceinline__ bool is_one() const { return len == 1u && limbs[0] == 1ULL; }
    __host__ __device__ __forceinline__ bool fits_u64() const { return len <= 1u; }
    __host__ __device__ __forceinline__ bool fits_u128() const { return len <= 2u; }
    __host__ __device__ __forceinline__ uint64_t as_u64() const { return (len == 0u) ? 0ULL : limbs[0]; }
    __host__ __device__ __forceinline__ uint64_t saturating_u64() const {
        if (len == 0u) return 0ULL;
        if (len == 1u) return limbs[0];
        return ~0ULL;
    }

    __host__ __device__ __forceinline__ void normalize() {
        while (len > 0u && limbs[len - 1u] == 0ULL) {
            --len;
        }
    }

    __host__ __device__ __forceinline__ uint32_t bit_len() const {
        if (len == 0u) return 0u;
        return len * 64u - clz64_portable(limbs[len - 1u]);
    }

    __host__ __device__ __forceinline__ bool bit(uint32_t idx) const {
        uint32_t wi = idx >> 6;
        if (wi >= len) return false;
        return ((limbs[wi] >> (idx & 63u)) & 1ULL) != 0ULL;
    }

    __host__ __device__ __forceinline__ uint32_t trailing_zeros() const {
        for (uint32_t i = 0u; i < len; ++i) {
            if (limbs[i] != 0ULL) {
                return i * 64u + ctz64_portable(limbs[i]);
            }
        }
        return 0u;
    }

    __host__ __device__ __forceinline__ uint64_t hash64() const {
        uint64_t h = static_cast<uint64_t>(len) * FX_K;
        for (uint32_t i = 0u; i < len; ++i) {
            h = (rotl64(h, 5u) ^ limbs[i]) * FX_K;
        }
        return mix64(h);
    }

    __host__ __device__ IN4IN_NOINLINE int cmp(const FlatLen& o) const {
        if (len != o.len) return (len < o.len) ? -1 : 1;
        for (int i = static_cast<int>(len) - 1; i >= 0; --i) {
            if (limbs[i] != o.limbs[i]) {
                return (limbs[i] < o.limbs[i]) ? -1 : 1;
            }
        }
        return 0;
    }

    __host__ __device__ __forceinline__ bool operator==(const FlatLen& o) const { return cmp(o) == 0; }
    __host__ __device__ __forceinline__ bool operator!=(const FlatLen& o) const { return cmp(o) != 0; }
    __host__ __device__ __forceinline__ bool operator<(const FlatLen& o) const { return cmp(o) < 0; }
    __host__ __device__ __forceinline__ bool operator<=(const FlatLen& o) const { return cmp(o) <= 0; }
    __host__ __device__ __forceinline__ bool operator>(const FlatLen& o) const { return cmp(o) > 0; }
    __host__ __device__ __forceinline__ bool operator>=(const FlatLen& o) const { return cmp(o) >= 0; }

    __host__ __device__ IN4IN_NOINLINE FlatLen add(const FlatLen& rhs) const {
        if (len == 0u) return rhs;
        if (rhs.len == 0u) return *this;
        uint32_t n = (len > rhs.len) ? len : rhs.len;
        FlatLen out = FlatLen::zero();
        uint64_t carry = 0ULL;
        for (uint32_t i = 0u; i < n; ++i) {
            uint64_t a = (i < len) ? limbs[i] : 0ULL;
            uint64_t b = (i < rhs.len) ? rhs.limbs[i] : 0ULL;
            uint64_t s1 = a + b;
            uint64_t c1 = (s1 < a) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            out.limbs[i] = s2;
            carry = c1 + c2;
        }
        if (carry != 0ULL && n < FLAT_MAX_LIMBS) {
            out.limbs[n] = carry;
            out.len = n + 1u;
        } else {
            out.len = n;
        }
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen sub(const FlatLen& rhs) const {
        if (rhs.len == 0u) return *this;
        FlatLen out = FlatLen::zero();
        uint64_t borrow = 0ULL;
        for (uint32_t i = 0u; i < len; ++i) {
            uint64_t a = limbs[i];
            uint64_t b = (i < rhs.len) ? rhs.limbs[i] : 0ULL;
            uint64_t d1 = a - b;
            uint64_t b1 = (a < b) ? 1ULL : 0ULL;
            uint64_t d2 = d1 - borrow;
            uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
            out.limbs[i] = d2;
            borrow = b1 + b2;
        }
        out.len = len;
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen shr(uint32_t shift) const {
        if (shift == 0u || len == 0u) return *this;
        uint32_t ws = shift >> 6;
        if (ws >= len) return FlatLen::zero();
        uint32_t bs = shift & 63u;
        uint32_t out_n = len - ws;
        FlatLen out = FlatLen::zero();
        if (bs == 0u) {
            for (uint32_t i = 0u; i < out_n; ++i) out.limbs[i] = limbs[i + ws];
        } else {
            uint32_t inv = 64u - bs;
            for (uint32_t i = 0u; i < out_n; ++i) {
                uint64_t lo = limbs[i + ws] >> bs;
                uint64_t hi = (i + ws + 1u < len) ? (limbs[i + ws + 1u] << inv) : 0ULL;
                out.limbs[i] = lo | hi;
            }
        }
        out.len = out_n;
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen shl(uint32_t shift) const {
        if (shift == 0u || len == 0u) return *this;
        uint32_t ws = shift >> 6;
        uint32_t bs = shift & 63u;
        FlatLen out = FlatLen::zero();
        if (bs == 0u) {
            for (uint32_t i = 0u; i < len && (i + ws) < FLAT_MAX_LIMBS; ++i) {
                out.limbs[i + ws] = limbs[i];
            }
            out.len = (len + ws <= FLAT_MAX_LIMBS) ? (len + ws) : FLAT_MAX_LIMBS;
        } else {
            uint32_t inv = 64u - bs;
            uint64_t carry = 0ULL;
            for (uint32_t i = 0u; i < len && (i + ws) < FLAT_MAX_LIMBS; ++i) {
                uint64_t w = limbs[i];
                out.limbs[i + ws] = (w << bs) | carry;
                carry = w >> inv;
            }
            if (carry != 0ULL && (len + ws) < FLAT_MAX_LIMBS) {
                out.limbs[len + ws] = carry;
                out.len = len + ws + 1u;
            } else {
                out.len = (len + ws <= FLAT_MAX_LIMBS) ? (len + ws) : FLAT_MAX_LIMBS;
            }
        }
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen mul_u64(uint64_t rhs) const {
        if (rhs == 0ULL || len == 0u) return FlatLen::zero();
        if (rhs == 1ULL) return *this;
        FlatLen out = FlatLen::zero();
        uint64_t carry = 0ULL;
        for (uint32_t i = 0u; i < len; ++i) {
            uint64_t hi = 0ULL, lo = 0ULL;
            mul64_128(limbs[i], rhs, hi, lo);
            uint64_t s = lo + carry;
            uint64_t c = (s < lo) ? 1ULL : 0ULL;
            out.limbs[i] = s;
            carry = hi + c;
        }
        if (carry != 0ULL && len < FLAT_MAX_LIMBS) {
            out.limbs[len] = carry;
            out.len = len + 1u;
        } else {
            out.len = len;
        }
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE FlatLen mul(const FlatLen& rhs) const {
        if (len == 0u || rhs.len == 0u) return FlatLen::zero();
        if (rhs.len == 1u) return mul_u64(rhs.limbs[0]);
        if (len == 1u) return rhs.mul_u64(limbs[0]);
        FlatLen out = FlatLen::zero();
        uint32_t out_n = len + rhs.len;
        if (out_n > FLAT_MAX_LIMBS) out_n = FLAT_MAX_LIMBS;
        for (uint32_t i = 0u; i < len; ++i) {
            uint64_t ai = limbs[i];
            if (ai == 0ULL) continue;
            uint64_t carry = 0ULL;
            for (uint32_t j = 0u; j < rhs.len && (i + j) < FLAT_MAX_LIMBS; ++j) {
                uint64_t hi = 0ULL, lo = 0ULL;
                mul64_128(ai, rhs.limbs[j], hi, lo);
                uint64_t s1 = lo + out.limbs[i + j];
                uint64_t c1 = (s1 < lo) ? 1ULL : 0ULL;
                uint64_t s2 = s1 + carry;
                uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
                out.limbs[i + j] = s2;
                carry = hi + c1 + c2;
            }
            if ((i + rhs.len) < FLAT_MAX_LIMBS) {
                out.limbs[i + rhs.len] += carry;
            }
        }
        out.len = out_n;
        out.normalize();
        return out;
    }

    __host__ __device__ IN4IN_NOINLINE void div_rem_u64(uint64_t d, FlatLen& q_out, uint64_t& r_out) const {
        q_out = FlatLen::zero();
        r_out = 0ULL;
        if (len == 0u) return;
        if (len == 1u) {
            uint64_t q = limbs[0] / d;
            r_out = limbs[0] % d;
            q_out = FlatLen::from_u64(q);
            return;
        }
        uint64_t rem = 0ULL;
        for (int i = static_cast<int>(len) - 1; i >= 0; --i) {
            uint64_t q = 0ULL, r = 0ULL;
            divmod128_by_64(rem, limbs[i], d, q, r);
            q_out.limbs[i] = q;
            rem = r;
        }
        q_out.len = len;
        q_out.normalize();
        r_out = rem;
    }

    __host__ __device__ IN4IN_NOINLINE void div_rem(const FlatLen& d, FlatLen& q_out, FlatLen& r_out) const {
        if (*this < d) {
            q_out = FlatLen::zero();
            r_out = *this;
            return;
        }
        if (*this == d) {
            q_out = FlatLen::one();
            r_out = FlatLen::zero();
            return;
        }
        if (d.len == 1u) {
            uint64_t rem64 = 0ULL;
            div_rem_u64(d.limbs[0], q_out, rem64);
            r_out = FlatLen::from_u64(rem64);
            return;
        }
        uint32_t nd = d.len;
        q_out = FlatLen::zero();
        uint64_t r[FLAT_MAX_LIMBS + 1u];
        for (uint32_t k = 0u; k <= nd; ++k) r[k] = 0ULL;

        uint32_t bl = bit_len();
        for (int bi = static_cast<int>(bl) - 1; bi >= 0; --bi) {
            uint64_t carry = bit(static_cast<uint32_t>(bi)) ? 1ULL : 0ULL;
            for (uint32_t k = 0u; k <= nd; ++k) {
                uint64_t next_c = r[k] >> 63;
                r[k] = (r[k] << 1) | carry;
                carry = next_c;
            }
            bool ge = (r[nd] != 0ULL);
            if (!ge) {
                ge = true;
                for (int k = static_cast<int>(nd) - 1; k >= 0; --k) {
                    if (r[k] != d.limbs[k]) {
                        ge = (r[k] > d.limbs[k]);
                        break;
                    }
                }
            }
            if (ge) {
                uint64_t borrow = 0ULL;
                for (uint32_t k = 0u; k < nd; ++k) {
                    uint64_t d1 = r[k] - d.limbs[k];
                    uint64_t b1 = (r[k] < d.limbs[k]) ? 1ULL : 0ULL;
                    uint64_t d2 = d1 - borrow;
                    uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
                    r[k] = d2;
                    borrow = b1 + b2;
                }
                r[nd] -= borrow;
                q_out.limbs[static_cast<uint32_t>(bi) >> 6] |= (1ULL << (static_cast<uint32_t>(bi) & 63u));
            }
        }
        q_out.len = len;
        q_out.normalize();
        r_out = FlatLen::zero();
        for (uint32_t k = 0u; k < nd; ++k) r_out.limbs[k] = r[k];
        r_out.len = nd;
        r_out.normalize();
    }

    __host__ __device__ IN4IN_NOINLINE static FlatLen gcd(const FlatLen& a_in, const FlatLen& b_in) {
        if (a_in.is_zero()) return b_in;
        if (b_in.is_zero()) return a_in;
        FlatLen a = a_in;
        FlatLen b = b_in;
        uint32_t tza = a.trailing_zeros();
        uint32_t tzb = b.trailing_zeros();
        uint32_t shift = (tza < tzb) ? tza : tzb;
        a = a.shr(tza);
        for (uint32_t iter = 0u; iter < 4096u; ++iter) {
            uint32_t tz = b.trailing_zeros();
            if (tz > 0u) b = b.shr(tz);
            if (a > b) {
                FlatLen tmp = a;
                a = b;
                b = tmp;
            }
            b = b.sub(a);
            if (b.is_zero()) return a.shl(shift);
        }
        return FlatLen::one();
    }
};

// =============================================================================
// Signed 1024-Bit Zero-Heap `FlatOff`
// =============================================================================

struct FlatOff {
    bool    neg;
    FlatLen mag;

    __host__ __device__ __forceinline__ static FlatOff zero() {
        return FlatOff{false, FlatLen::zero()};
    }
    __host__ __device__ __forceinline__ static FlatOff from_len(const FlatLen& m) {
        return FlatOff{false, m};
    }
    __host__ __device__ __forceinline__ static FlatOff from_neg_len(const FlatLen& m) {
        return m.is_zero() ? zero() : FlatOff{true, m};
    }
    __host__ __device__ __forceinline__ static FlatOff from_diff(const FlatLen& a, const FlatLen& b) {
        if (a >= b) return from_len(a.sub(b));
        return from_neg_len(b.sub(a));
    }
    __host__ __device__ __forceinline__ bool is_zero() const { return mag.is_zero(); }
    __host__ __device__ __forceinline__ FlatOff negate() const {
        return mag.is_zero() ? zero() : FlatOff{!neg, mag};
    }
    __host__ __device__ __forceinline__ FlatOff add_len(const FlatLen& d) const {
        if (d.is_zero()) return *this;
        if (!neg) return from_len(mag.add(d));
        if (d >= mag) return from_len(d.sub(mag));
        return from_neg_len(mag.sub(d));
    }
    __host__ __device__ __forceinline__ FlatOff sub_len(const FlatLen& d) const {
        if (d.is_zero()) return *this;
        if (neg) return from_neg_len(mag.add(d));
        if (mag >= d) return from_len(mag.sub(d));
        return from_neg_len(d.sub(mag));
    }
    __host__ __device__ __forceinline__ FlatLen euclid_rem(const FlatLen& m) const {
        FlatLen q{}, r{};
        mag.div_rem(m, q, r);
        if (!neg || r.is_zero()) return r;
        return m.sub(r);
    }
    __host__ __device__ __forceinline__ bool overlap_bounds(
        const FlatLen& la, const FlatLen& lb,
        FlatLen& ov_lo, FlatLen& ov_len, FlatLen& b_start
    ) const {
        if (neg) {
            if (mag >= lb) return false;
            FlatLen b_end_in_a = lb.sub(mag);
            FlatLen ov_hi = (la <= b_end_in_a) ? la : b_end_in_a;
            if (ov_hi.is_zero()) return false;
            ov_lo = FlatLen::zero();
            ov_len = ov_hi;
            b_start = mag;
            return true;
        } else {
            if (mag >= la) return false;
            FlatLen b_end_in_a = mag.add(lb);
            FlatLen ov_hi = (la <= b_end_in_a) ? la : b_end_in_a;
            if (ov_hi <= mag) return false;
            ov_lo = mag;
            ov_len = ov_hi.sub(mag);
            b_start = FlatLen::zero();
            return true;
        }
    }
    __host__ __device__ __forceinline__ uint64_t hash64() const {
        return mix64(mag.hash64() ^ (neg ? 0x9e3779b97f4a7c15ULL : 0ULL));
    }
};

// =============================================================================
// Karp-Rabin Modular Helpers (Zero Dynamic Memory, Iterative, 1024-bit Safe)
// =============================================================================

__host__ __device__ __forceinline__ uint64_t pow_mod_p1_u64(uint64_t base, uint64_t exp) {
    uint64_t res = 1ULL;
    uint64_t cur = base;
    while (exp > 0ULL) {
        if (exp & 1ULL) res = mul_mod_p1(res, cur);
        exp >>= 1;
        if (exp > 0ULL) cur = mul_mod_p1(cur, cur);
    }
    return res;
}

__host__ __device__ __forceinline__ uint64_t pow_mod_p2_u64(uint64_t base, uint64_t exp) {
    uint64_t res = 1ULL;
    uint64_t cur = base;
    while (exp > 0ULL) {
        if (exp & 1ULL) res = mul_mod_p2(res, cur);
        exp >>= 1;
        if (exp > 0ULL) cur = mul_mod_p2(cur, cur);
    }
    return res;
}

__host__ __device__ IN4IN_NOINLINE uint64_t pow_mod_p1_len(uint64_t base, const FlatLen& exp) {
    uint32_t bl = exp.bit_len();
    uint64_t res = 1ULL;
    for (uint32_t i = 0u; i < bl; ++i) {
        if (exp.bit(i)) res = mul_mod_p1(res, base);
        if (i + 1u < bl) base = mul_mod_p1(base, base);
    }
    return res;
}

__host__ __device__ IN4IN_NOINLINE uint64_t pow_mod_p2_len(uint64_t base, const FlatLen& exp) {
    uint32_t bl = exp.bit_len();
    uint64_t res = 1ULL;
    for (uint32_t i = 0u; i < bl; ++i) {
        if (exp.bit(i)) res = mul_mod_p2(res, base);
        if (i + 1u < bl) base = mul_mod_p2(base, base);
    }
    return res;
}

__host__ __device__ IN4IN_NOINLINE uint64_t geom_sum_mod_p1_len(uint64_t r, const FlatLen& c) {
    if (c.is_zero()) return 0ULL;
    if (r == 1ULL) {
        FlatLen q{};
        uint64_t rem = 0ULL;
        c.div_rem_u64(KR_P1, q, rem);
        return rem;
    }
    uint32_t bl = c.bit_len();
    uint64_t res = 0ULL;
    uint64_t cur_sum = 1ULL;
    uint64_t cur_pow = r;
    for (uint32_t i = 0u; i < bl; ++i) {
        if (c.bit(i)) res = add_mod_p1(mul_mod_p1(res, cur_pow), cur_sum);
        if (i + 1u < bl) {
            cur_sum = mul_mod_p1(cur_sum, add_mod_p1(1ULL, cur_pow));
            cur_pow = mul_mod_p1(cur_pow, cur_pow);
        }
    }
    return res;
}

__host__ __device__ IN4IN_NOINLINE uint64_t geom_sum_mod_p2_len(uint64_t r, const FlatLen& c) {
    if (c.is_zero()) return 0ULL;
    if (r == 1ULL) {
        FlatLen q{};
        uint64_t rem = 0ULL;
        c.div_rem_u64(KR_P2, q, rem);
        return rem;
    }
    uint32_t bl = c.bit_len();
    uint64_t res = 0ULL;
    uint64_t cur_sum = 1ULL;
    uint64_t cur_pow = r;
    for (uint32_t i = 0u; i < bl; ++i) {
        if (c.bit(i)) res = add_mod_p2(mul_mod_p2(res, cur_pow), cur_sum);
        if (i + 1u < bl) {
            cur_sum = mul_mod_p2(cur_sum, add_mod_p2(1ULL, cur_pow));
            cur_pow = mul_mod_p2(cur_pow, cur_pow);
        }
    }
    return res;
}

__host__ __device__ __forceinline__ void zeros_hash_and_pow_len(
    const FlatLen& k, uint64_t& h1_out, uint64_t& h2_out, uint64_t& p1_out, uint64_t& p2_out
) {
    h1_out = geom_sum_mod_p1_len(KR_B1, k);
    h2_out = geom_sum_mod_p2_len(KR_B2, k);
    p1_out = pow_mod_p1_len(KR_B1, k);
    p2_out = pow_mod_p2_len(KR_B2, k);
}

__host__ __device__ __forceinline__ void ones_hash_and_pow_len(
    const FlatLen& k, uint64_t& h1_out, uint64_t& h2_out, uint64_t& p1_out, uint64_t& p2_out
) {
    uint64_t zh1 = 0ULL, zh2 = 0ULL;
    zeros_hash_and_pow_len(k, zh1, zh2, p1_out, p2_out);
    h1_out = add_mod_p1(zh1, zh1);
    h2_out = add_mod_p2(zh2, zh2);
}

__host__ __device__ IN4IN_NOINLINE void lit_stats_msb(
    uint64_t bits, uint32_t len,
    uint64_t& lz, uint64_t& lo, uint64_t& tz, uint64_t& to,
    uint64_t& h1, uint64_t& h2, uint64_t& p1, uint64_t& p2
) {
    uint64_t b = bits & mask_high_bits(len);
    if (len == 0u) {
        lz = lo = tz = to = 0ULL;
        h1 = h2 = 0ULL;
        p1 = p2 = 1ULL;
        return;
    }
    if (b == 0ULL) {
        lz = tz = len;
        lo = to = 0ULL;
    } else if (b == mask_high_bits(len)) {
        lo = to = len;
        lz = tz = 0ULL;
    } else {
        lz = clz64_portable(b);
        if (lz > len) lz = len;
        lo = clz64_portable(~b);
        if (lo > len) lo = len;
        uint64_t aligned = b >> (64u - len);
        tz = ctz64_portable(aligned);
        if (tz > len) tz = len;
        uint64_t mask_lo = (len == 64u) ? ~0ULL : ((1ULL << len) - 1ULL);
        to = ctz64_portable((~aligned) & mask_lo);
        if (to > len) to = len;
    }
    h1 = 0ULL;
    h2 = 0ULL;
    p1 = 1ULL;
    p2 = 1ULL;
    for (uint32_t i = 0u; i < len; ++i) {
        uint64_t d = ((b >> (63u - i)) & 1ULL) + 1ULL; // '0'->1, '1'->2 (matches bigint.rs!)
        h1 = add_mod_p1(mul_mod_p1(h1, KR_B1), d);
        h2 = add_mod_p2(mul_mod_p2(h2, KR_B2), d);
        p1 = mul_mod_p1(p1, KR_B1);
        p2 = mul_mod_p2(p2, KR_B2);
    }
}

// =============================================================================
// Device + Host ABA-Tagged 64-Bit Treiber `BigLimbSlab` (64B/Slot, 384b/Slot)
// =============================================================================

struct BigLimbCtrl {
    uint64_t free_head; // (epoch_tag32 << 32) | head_idx32
    uint32_t bump;      // starts at 1 (0 = NULL)
    uint32_t cap;
    uint32_t live;
    uint32_t peak;
    uint32_t allocated;
    uint32_t reclaimed;
};

__host__ __device__ __forceinline__ uint32_t biglimb_alloc_raw(BigLimbSlot* slots, BigLimbCtrl* ctrl) {
    for (int i = 0; i < 64; ++i) {
        uint64_t head = cta_atomic_load_u64(&ctrl->free_head);
        uint32_t idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        if (idx == 0u) {
            uint32_t fresh = cta_atomic_add_u32(&ctrl->bump, 1u);
            if (fresh >= ctrl->cap) return 0u;
            cta_atomic_add_u32(&ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
            cta_max_u32(&ctrl->peak, lv);
            return fresh;
        }
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        uint32_t next = cta_atomic_load_u32(&slots[idx].next_idx);
        uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(next);
        if (cta_atomic_cas_u64(&ctrl->free_head, head, nh) == head) {
            cta_atomic_add_u32(&ctrl->allocated, 1u);
            uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
            cta_max_u32(&ctrl->peak, lv);
            return idx;
        }
    }
    uint32_t fresh = cta_atomic_add_u32(&ctrl->bump, 1u);
    if (fresh >= ctrl->cap) return 0u;
    cta_atomic_add_u32(&ctrl->allocated, 1u);
    uint32_t lv = cta_atomic_add_u32(&ctrl->live, 1u) + 1u;
    cta_max_u32(&ctrl->peak, lv);
    return fresh;
}

__host__ __device__ __forceinline__ void biglimb_free_raw(BigLimbSlot* slots, BigLimbCtrl* ctrl, uint32_t idx) {
    if (idx == 0u) return;
    cta_atomic_add_u32(&ctrl->reclaimed, 1u);
    cta_atomic_sub_u32(&ctrl->live, 1u);
    for (int i = 0; i < 1024; ++i) {
        uint64_t head = cta_atomic_load_u64(&ctrl->free_head);
        uint32_t old_idx = static_cast<uint32_t>(head & 0xFFFFFFFFULL);
        uint32_t tag = static_cast<uint32_t>(head >> 32);
        slots[idx].next_idx = old_idx;
        cta_fence();
        uint64_t nh = (static_cast<uint64_t>(tag + 1u) << 32) | static_cast<uint64_t>(idx);
        if (cta_atomic_cas_u64(&ctrl->free_head, head, nh) == head) {
            return;
        }
    }
}

__host__ __device__ IN4IN_NOINLINE uint32_t biglimb_store_len(
    BigLimbSlot* slots, BigLimbCtrl* ctrl, const FlatLen& v
) {
    uint32_t total = v.len;
    if (total == 0u) return 0u;
    uint32_t bl = v.bit_len();
    uint32_t num_chunks = (total + 5u) / 6u;
    uint32_t next_idx = 0u;
    for (int c = static_cast<int>(num_chunks) - 1; c >= 0; --c) {
        uint32_t idx = biglimb_alloc_raw(slots, ctrl);
        if (idx == 0u) return 0u;
        uint32_t base = static_cast<uint32_t>(c) * 6u;
        uint32_t chunk_n = (total - base < 6u) ? (total - base) : 6u;
        for (uint32_t j = 0u; j < 6u; ++j) {
            slots[idx].limbs[j] = (j < chunk_n) ? v.limbs[base + j] : 0ULL;
        }
        slots[idx].next_idx = next_idx;
        slots[idx].meta = (chunk_n << 16) | total;
        slots[idx].bit_len = bl;
        cta_fence();
        cta_atomic_store_u32(&slots[idx].rc, 1u);
        next_idx = idx;
    }
    return next_idx;
}

__host__ __device__ IN4IN_NOINLINE FlatLen biglimb_load_len(const BigLimbSlot* slots, uint32_t head_idx) {
    FlatLen out = FlatLen::zero();
    uint32_t cur = head_idx;
    uint32_t pos = 0u;
    while (cur != 0u && pos < FLAT_MAX_LIMBS) {
        const BigLimbSlot& sl = slots[cur];
        uint32_t chunk_n = cta_ld_ca_u32(&sl.meta) >> 16;
        for (uint32_t j = 0u; j < chunk_n && pos < FLAT_MAX_LIMBS; ++j) {
            out.limbs[pos++] = cta_ld_ca_u64(&sl.limbs[j]);
        }
        cur = cta_ld_ca_u32(&sl.next_idx);
    }
    out.len = pos;
    out.normalize();
    return out;
}

__host__ __device__ __forceinline__ void biglimb_retain(BigLimbSlot* slots, uint32_t idx) {
    if (idx != 0u) {
        cta_atomic_add_u32(&slots[idx].rc, 1u);
    }
}

__host__ __device__ __forceinline__ void biglimb_release(BigLimbSlot* slots, BigLimbCtrl* ctrl, uint32_t idx) {
    while (idx != 0u) {
        uint32_t prev = cta_atomic_sub_u32(&slots[idx].rc, 1u);
        if (prev == 1u) {
            uint32_t nxt = slots[idx].next_idx;
            biglimb_free_raw(slots, ctrl, idx);
            idx = nxt;
        } else {
            break;
        }
    }
}

} // namespace in4in
