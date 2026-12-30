"""Sprint 70E1 Master Live Audit (`< 55s`, self-contained, 0 RationalNet diffs, ZERO Classical.choice):
  - Pillar 1 (Atlas #33 — HISTORIC FIRST Dormant-`e9`!): `Asym_L12R4_zc4e1_zc11e9(2391)` (`86`c / `106` AST,
    `1,618` unfiltered words), extending the unbroken asymmetric dormant ladder `L6R4(e2) -> L6R4(e3) -> L7R4(e4)
    -> L8R4(e5) -> L9R4(e6) -> L10R4(e7) -> L11R4(e8) -> L12R4(e9)` to exponent `e9` (`r_K = 3 < 4 = r_+ = r_NFA`,
    exact `M_3(Z)` WFA3 `0 / 1,618`, `182` custom, `21` digits, order-4 `M[-1]`, `7v / 11e` Moser-spindle
    `H_7` core `tri = [0, 2, 6]`, contracted `72`-custom `0 / 1,618` NFA4, `190 / 190` peeling,
    `2,391 / 2,391` `0` RationalNet diffs).
  - Pillar 2 (Atlas #34 — 34/34 Atlas & 55,726 > 55,000 Unfiltered Words Milestone + All-Time 3,436w Record!):
    `Cpl_R2L7_zc6e4(8109)` (`42`c / `50` AST, `3,436` unfiltered words), coupled-left-square active-`e4` `1^5`
    Side-B closure (`omega = 3 < 4 = r_K = r_+ = r_NFA`, `EmThreeFactorObsSchema 4` `28 / 28`, sharp `H_7` onset
    `W = 1,081 -> 1,082` (`step = 5,349`) + `+636w / +2,760st` lag to `W = 1,718` (`step = 8,109`),
    `has_K4 = False`, contracted `170`-custom `0 / 3,436` NFA4, `8,109 / 8,109` `0` RationalNet diffs).
  - `34 / 34` Global Unfiltered Atlas Milestone (`55,726 > 55,000` unfiltered words, `27,863` positive words,
    `18` Side A + `16` Side B, `0` exceptions, spanning `e1..e9`) + strict 16-token Lean `4.24.0` hygiene
    (`rawForb = 0` on BOTH `.lean` files) + `.olean` & constructive ZERO-`Classical.choice`
    `axiom_audit_output.txt` (`19 / 19` headline theorems strictly `[]` or `[propext, Quot.sound]`).
"""
import sys, re, json, zlib, base64, time
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

for p in (
    ROOT / "sprint_57" / "05_cpl_h7jk1_gap2_and_omega4_chi5_hunt",
    ROOT / "sprint_55" / "05_exact_rk4_and_parametric_unfiltered_sep",
    ROOT / "sprint_54" / "05_second_fulltrace_and_higher_unfiltered_sep",
    ROOT / "sprint_53" / "05_unbounded_global_unfiltered_rk_vs_rplus",
    ROOT / "sprint_49" / "05_unbounded_parametric_tswap_and_global_c5",
    ROOT / "sprint_48" / "05_iterated_swap_km_and_reachable_c5_dichotomy",
    ROOT / "sprint_46" / "05_reachable_promise_rank_and_interface2_comm",
    ROOT / "sprint_45" / "02_beta_free_hybrid_bk_solver",
    ROOT / "sprint_44" / "01_conjsh_sqff_laser_falsifier",
    ROOT / "s8s10-cdd101" / "prototypes" / "dynamic_bk" / "Main",
    ROOT / "s8s10-cdd101" / "prototypes" / "dynamic_bk" / "BetaGeneral",
):
    if p.exists() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

import probe_promise_rank_and_fronts as p46
import parametric_km_and_global_c5 as p49
import cpl_h7jk1_and_omega4_audit as s57
import exact_rk4_and_parametric_unf_audit as s55
s53 = s55.s54.s53
p49.GLOBAL_DEADLINE = time.perf_counter() + 53.0
s55.s54.GLOBAL_DEADLINE = time.perf_counter() + 53.0

lam, app = p46.lam, p46.app
LC, RC, ZC = s57.left_chain, s57.right_chain, s57.make_zero_church_body

CERTS_B64 = (
    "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"
    "aNV8Pti67hKQvRJM60leo1xIYfXE5MtlbuFPEsh8LwCLPlm63YOz+2XLRcSxxMQBBqJz8Z63Ouqa6erJq1WWJE+/LfqLXPzJnr/u"
    "t87IOTxfVp1HX5P0Zk7XWJfs1PX2C/G+V6T9e2zxz0qotq0d1k3BBShcdwWfI+nYD3qo0C0vWuy6ptqjuP8x93Io6reuBLv/Hqzf"
    "/pILfZFdCNY9Xtvgq6rgCXMhqIeWlGfpv9PY+/Jz1VWc3istAUaky43TMNvH/h9XYlZzYpeV93CpqiVgfmrJZXSU4VoG07VSOCSx"
    "LoxCvkCKHtn3vDJpti2ZQ7ogrQx+vGyDVMsFMXesSV3Ahg1S8BOSk77vCRszMTaSxMUbYviLl3BBPpREL2H3qomqNPlSpn2zwhPn"
    "gxa73zj2LF7gw+iQg7nE2NEnwwV03VJuKfb0up+pwn/3G6JiK8Oyq3bOP5abLjFcqmfzO8wL9uzjDWM9yldZnbor/ftdLD1clFz4"
    "k4QyOjG2+o+zXsOeC/YT1RDOuDjFJc2yPZpbnxIvs+DVYK7VIS1T9JSEgi1x9M6YlwLUSIbjcvrGDYwbXumqtTuCJV6YkgXwj1sd"
    "n0uHliXg3XvwJV3XnaV5IZfWz7FMl3NJf1ti0i8pydto8Nlhd8iGydftu/BJ1Ke3B4ohdqVpm1K0TTnaRuzXjjo/tEOKsrONTKMd"
    "fTMe5WGbznh21jOzVf3IZWnaTqr5HirKzDalZps2QmnaCqkpMduUmW1KzXoRflPEuSnh2qJ/13gUjm5KqzalVOtUPSlZUjsKyqsx"
    "V422arS166pSyVXuU5UnVhWcqxpzrbq36qrnlosf1UZ5Yi/er2uvLJ3XeKoCh1WjKooklukV1F7Cp/NezazxFI2kaEejIuoJEm5H"
    "nV+pbG0spX2TiqhUlLUuGklRtrpoe4AiWhXlRAVKiQKkROFQYvbCCvFXKJQoGEoUBMWODqH2jR6aw6l1VK5cY85KywuAEoVAiYKg"
    "RCFPoqAnUdiTKNyJHdWP3iiLzoKdROFOooAnUciTKOhJFPYkCncSBTeJ2TeeEB0EMYnCmERla2P23H7xlurTE/3ZS0h0lyf8RSsh"
    "S6KgJVHYkihwSRSwJApZEgUtidn36FKWWcCSKGRJ9C0zvG5AkJIoTEkUqCQKVRIFK7GjIwvUZ3CAgRIoor8gJVHp5ihkSRS0JApR"
    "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"
    "fVsKEq96kLJ3r35f8XFtIu2uTlxVG2FVaDyrM3ZlxqrGeFN58b7a4n2lxfsKi2+prhhfr7AQ536uyiKuSotdZeH7WN/VFvGquBja"
    "NMqh9MDlgVQLVl5v6DhwcKDewLCBXs+0oNTjQKUVe81ir8zOoChUNGsxWWBjCNaImtiejqII+05BhCoiKIMAZ5UPwszsO4oZROi6"
    "B+Cr8+gJKFM+upGyV0oi7Jz1iUE+jFzD2DBtXNP6ndbPtDHMSdSeOgaYGlWdoE2+VaPA3oGRzXMj4hxtFjyqR2JymfEQh4IA/m8o"
    "eEmS7+C2Kn/k6AlV7VavbE6+yTpRDR51l8fcebO0cvJsQNhVeBJf156Ez8tPMpsDvy5CeVagPGpP7sKT/Cg5UZnJ++qSrqISMh5x"
    "1Y60VSuiHVhWrcj0neJVGxJXfUhe9SG7DiR7LUgl9dl89/erLsSu2Qi8LmR+Ug9CjYjdN6jSoUyH3dQi+yId6BsUj9eGsDtmWnUg"
    "8ys1INR/sFt1WnUgZdWC7BoQWGDnjJCo1asWRBVHcdV95FX7Ud/Vf1D7kVf9B3UfY9V+hEfdx6r50K47z3qP+qbmw+s5nnUbX6vX"
    "KKs2Y6z6DOoy8tvajK/WY3xWh1FWLQayVletRVj1Fp/VWXxeY4HBcddWUDNlv8mjAfkgD2/8wqDBssHEwerB/MEOwiDCMsJEwmrC"
    "fMKOwqDCssLEwtbC6ML6wgzDHsMww0LDVMN6w4zDnsOww9bD6MP6wwzEHsQwxELEVMRmxHjElMSmxLjEysTcxO7EAMUSxSTFNsVI"
    "xVrFbMV+xZDFosW0xdDF4sX0xQbGGMYqxjzGTsZ0xobGmMaqxrzGzsbgxvLGBMcWxyjHOsdMx17HcMeCx5THpse4x8rH3MfuxwHA"
    "E8AlwDfAScBbwG2oUgf2PJWk2XUUA7BC4z+OCB4Jrgk+Cs4KXou2CLU5ikODe4Ofg8OD54MLhC+EU4R3hJuEv4TjhAeFK4VPhXOF"
    "q4XPhfOFF4Y7hl+Gl4a7ht+GA4cnh0uHb4eTh7eH74cTiDeIW4h/iKOIx4jriA+JM4lXiXuJn4nDifuJH4pDimeKi4qvitOK94ob"
    "iz/ru413tpQ68HlxfvGCcYfxi3GQ8ZRxmfGdm3Z3t2uoUWr4VMTHeRYv68PohX+Oo47HjuuOD48zj1ePe4+zj9eP+08cgIAAkQFC"
    "BMQKCBoQPSCMQDyBwAIRBkINxBwIPhCFIBxBXIIABZEKQhbELghiEM0grEF8g0AHEQ9CH8RACIYQFSE8QpyEgAmRE0IoRFUIrxBn"
    "IeBC5IUQDLEYgjJEZwjTELkhhEMsh6AO0R3CPMR7CPwQASIUREyI4BBRIsJFxI0IIBFJIqREbIkgE9Emwk7EnwhEEZEiNEWMimAV"
    "USvCV11lkdaOwkgQv4NqIvafsnZGS+JhBMaIkBEqI3BGBI1QGjE1gmtE2Qi3EXcjAEckjpAcsTmCdETrCNsRvyOQR0SP0B4xPoJ9"
    "RP0I/xEHJCBIeJA4IQFDIoeEEIklElQkukiYkXgjgUcikIQiiUkSnCRKSbiSuCUBTCKZhDR9XzS7ZvQk7En8k0AoEVFCo8RICZYS"
    "NSV8ShyVgCqRVUKsxFoJuhJ9JQxLUJboLGFa4rW+OTmLPbWkXLd+qDTFGMAaGGzhZe2wCTAKqDlV0am1s3lNIJmIMqFlYswEm4k6"
    "E34mDk1Amsg0IWpi1QStiV4TxiaeTWCbCDehbmLeBL8JhRMTJzhOlJxwOXFzAuhE0gmpE1snyE60nbA78XcC8UTkCc0ToydYT9Se"
    "8D1xfAL6RPYJ8RPrJ+hP9J80APkAEgNkCEgVkDMgeUAWgXQCeQUSDGQaSDmQeyAJQTaCtAT5CRIVZCxIXZDDIJlBVoP0BnkOEh5k"
    "PkiBkAshKUJ2hDQJ+RISJ2RQSKWQUyG5QpaFdIsSL8rBKB2jzIySNMrXKHWjLI4SOsrtKM2jjI+SP8oDKSWk7JASRcoZKX2kTJKS"
    "SsovKdWkrJMSUMpFKS2lDJWSVcpbKYWlbJYSW8pxKd2lzJeSYMqHKTWmLJkSZsqdKY2mjJqSa8qzKeWm7JsSccrJKT2nTJ2Sdsrf"
    "KZWnrJ4SfMr1Ke2nDKCSgcoLKkWobKESh8ohKp2ozKKSjMo3KvWoLKQSkspNKk2pjKWSl8pjKqWp7KYSncp5Kv2pTKiSosqPKlUa"
    "3V6m0HpVWuNyyH5WsbWAm7DH7WkZ1LKo4ZHsav8nhhKN5cLoX2SCW/r3h0gDKyOs5LDyxEoZK3usRLJyytH/oSZYRtJZ+WelopWV"
    "VoJauWqlrZXBVjJbeW2luJXtVuJbOXClw5UZV5Jc+XKlzpVFV0JduXWl2ZVxV/JdeXil5JWdV6JeOXul75XJV1Jf+X2l+pX1FwBA"
    "WADBAoQQEFhAuAFBCIQmiP5PsEC/5OXrNFYRO/RLKmVXLTtUS6pop6Sd8IfADcI5CPIg9ENc/wSW/jUwnaMxAgx+QlAKoSoEsBDW"
    "QrALITAExhAuQxANoTUE3BCGQ3AOITsE8hDeQ9APoUAECBE2RDARIUYEHhGORJASoUsENBHmRPATIVEEShE+RVAVoVYEYBGWRbAW"
    "IVwEdhHuRRAYoWEEjBFGRnAZIWcEohGeRtAaoWwEuBH2RjAcIXIEzhFOR5AdoXcE5BGmR/AeIX0E+hH+R1AgoYIEEBJWSLAhIYgE"
    "JhKuSBAjoY0EPBIGSXAkIZMEUhJeSdAloZgEaBK2STAnIZ4EfhIOSpAooaMElBJmSvApIakEqhK+SlAroa4EwBIWS7AsIbQE1hJu"
    "SxAuobkE7BLGS3AvIb8EAhMeTNAwocQEGBN2TDAyIcoELhPOTJAzoc8ERBMmTfA0IdUEWhN+TVA2odoEcBPWTbA3IeAEhhMuThA5"
    "oeUEnBOGTnA6IesEshPeTtA7ofAEyBM2TzA9IfYE3hOOT5A+ofsE9BPmT/A/IQEFChQ+UFBBoQYFIBSWULBCIQwFNhTuUBBEoREF"
    "TBRGUXBFkIuf1+CbNP31r/8CzU/fsA=="
)
CERTS = json.loads(zlib.decompress(base64.b64decode(CERTS_B64)).decode("utf-8"))

FORBIDDEN = [
    "sorry", "admit", "axiom", "native_decide", "decide!", "unsafe", "partial",
    "implemented_by", "extern", "ofReduceBool", "dbg_trace", "import", "opaque",
    "Classical.choice", "trustCompiler", "sorryAx",
]


def inv_word(w):
    return tuple(-x for x in reversed(w))


def ast_size(t):
    if isinstance(t, int):
        return 1
    if len(t) == 1:
        return 1 + ast_size(t[0])
    return 1 + ast_size(t[0]) + ast_size(t[1])


def extract_trace(tm, max_steps, stop_at_W=None):
    cn = p49.CausalNet(tm, mode="fifo", b_ladder=(3, 6, 12), measure_all_comm_exact=False, work_limit=400_000)
    init_cells = len(cn.nodes)
    wf = {}
    pw = []
    first_step = {}
    seen_comms = 0
    for _ in range(1, max_steps + 1):
        if not cn.todo:
            break
        cn.step()
        while seen_comms < len(cn.captured_comms):
            st, _sgn, zp, _wl, _ = cn.captured_comms[seen_comms]
            seen_comms += 1
            raw = cn.dag.expand_atoms(zp)
            if raw is None:
                continue
            w = p46.free_reduce(raw)
            if w not in wf:
                wf[w] = len(pw)
                first_step[len(pw)] = st
                pw.append(w)
        if stop_at_W is not None and len(pw) >= stop_at_W:
            break
    return pw, first_step, init_cells


def verify_rational_net_parity(tm, steps, tcap=25.0):
    r = p49.check_rational_parity_fifo(tm, steps, tcap=tcap)
    assert r["steps_checked"] == steps and r["diffs"] == 0, f"RationalNet parity failed: {r}"
    return r


def eval_nfa4(cert, pw, nw):
    init = cert["init"]
    acc = cert["acc"]
    cust = {int(k): v for k, v in cert["custom"].items()}
    full = set(cert["full"])
    zero = set(cert["zero"])

    def run(w):
        m = init
        for a in w:
            if a in zero:
                return False
            if a in full:
                if m == 0:
                    return False
                m = 15
            elif a in cust:
                r = cust[a]
                nm = 0
                if m & 1:
                    nm |= r[0]
                if m & 2:
                    nm |= r[1]
                if m & 4:
                    nm |= r[2]
                if m & 8:
                    nm |= r[3]
                m = nm
                if m == 0:
                    return False
        return (m & acc) != 0

    return sum(1 for w in pw if not run(w)), sum(1 for b in nw if run(b))


def eval_wfa3_with_stats(cert, pw, nw):
    cust = {int(k): v for k, v in cert["custom"].items()}
    zero = set(cert["zero"])
    tot_muls = 0

    def run(w):
        nonlocal tot_muls
        v0, v1, v2 = 1, 0, 0
        for a in w:
            if a in zero:
                return 0
            m = cust.get(a)
            if m is not None:
                tot_muls += 1
                v0, v1, v2 = (
                    v0 * m[0] + v1 * m[3] + v2 * m[6],
                    v0 * m[1] + v1 * m[4] + v2 * m[7],
                    v0 * m[2] + v1 * m[5] + v2 * m[8],
                )
        return v2

    pe = sum(1 for w in pw if run(w) == 0)
    ne = sum(1 for b in nw if run(b) != 0)
    max_mat_abs = max(abs(x) for m in cust.values() for x in m)
    return pe, ne, max_mat_abs, len(str(max_mat_abs)), tot_muls


def mat3_mul(A, B):
    return [sum(A[3 * i + k] * B[3 * k + j] for k in range(3)) for i in range(3) for j in range(3)]


def graph_stats(pw, check_col=True):
    nw = [inv_word(w) for w in pw]
    n, ab, db, reps, id2sp = s53.build_full_graph(pw, nw)
    has_k4 = False
    for i in range(n):
        m1 = ab[i] & ~((1 << (i + 1)) - 1)
        while m1:
            j = (m1 & -m1).bit_length() - 1
            m1 &= m1 - 1
            m2 = m1 & ab[j]
            while m2:
                k = (m2 & -m2).bit_length() - 1
                m2 &= m2 - 1
                if m2 & ab[k]:
                    has_k4 = True
                    break
            if has_k4:
                break
        if has_k4:
            break
    out = {"W": len(pw), "twin_reps": n, "has_K4": has_k4}
    if check_col:
        is3 = False if has_k4 else s53.is_kcol(n, ab, 3, node_limit=200000)
        is4 = True if is3 else s53.is_kcol(n, ab, 4, node_limit=200000)
        out["is_3col"] = is3
        out["is_4col"] = is4
    return out


def check_peeling(pw):
    nw = [inv_word(w) for w in pw]
    w_lets = {a for w in pw for a in w}
    b_lets = {a for b in nw for a in b}
    killers = b_lets - w_lets
    nkB = [b for b in nw if not (set(b) & killers)]
    free = sorted(w_lets & {a for b in nkB for a in b})
    rem_f = set(free)
    rem_b = list(nkB)
    while rem_f:
        pick = None
        for a in sorted(rem_f):
            bs = [b for b in rem_b if a in b]
            if not bs or all(b.count(a) == 1 for b in bs):
                pick = a
                break
        if pick is None:
            break
        rem_f.remove(pick)
        rem_b = [b for b in rem_b if pick not in b]
    return {
        "free_total": len(free),
        "peeled": len(free) - len(rem_f),
        "unpeeled": len(rem_f),
        "nkB": len(nkB),
        "killers": len(killers),
    }


def verify_obs_em(obs, expected_m, pw, nw):
    pw_idx = {w: i for i, w in enumerate(pw)}
    nw_idx = {b: i for i, b in enumerate(nw)}
    U, V = obs["U"], obs["V"]
    m1, m2, m3 = obs["m1"], obs["m2"], obs["m3"]
    assert obs["m"] == expected_m and m1 == [1]
    mid = m1 * (expected_m + 1) + m2 + m3
    w_used = []
    b_used = []
    for i in range(3):
        w = tuple(U[i] + V[i])
        assert w in pw_idx
        w_used.append(pw_idx[w])
        b = tuple(U[i] + mid + obs["tail"])
        assert b in nw_idx
        b_used.append(nw_idx[b])
        for j in range(i + 1, 3):
            be = tuple(U[i] + V[j])
            assert be in nw_idx
            b_used.append(nw_idx[be])
    wp = tuple(obs["pre"] + obs["tail"])
    assert wp in pw_idx
    w_used.append(pw_idx[wp])
    for (fl, P, Q) in [(m1, obs["P1"], obs["Q1"]), (m2, obs["P2"], obs["Q2"]), (m3, obs["P3"], obs["Q3"])]:
        for i in range(3):
            wd = tuple(P[i] + fl + Q[i])
            assert wd in pw_idx
            w_used.append(pw_idx[wd])
            for j in range(i + 1, 3):
                be = tuple(P[i] + fl + Q[j])
                assert be in nw_idx
                b_used.append(nw_idx[be])
    return {
        "m": expected_m,
        "mid": mid,
        "pre": obs["pre"],
        "tail": obs["tail"],
        "verified_words": "28/28 (13 W + 15 B)",
        "max_W_idx": max(w_used),
        "max_B_idx": max(b_used),
    }


def main():
    results = {
        "sprint": "70E1",
        "track": "34/34 Zero-Choice Atlas Milestone (55,726 > 55,000 Unfiltered Words!) & Historic Dormant-e9 Closure",
    }

    # =========================================================================
    # PILLAR 1: Atlas #33 Asym_L12R4_zc4e1_zc11e9(2391) [Side A, FIRST Dormant-e9!]
    # =========================================================================
    print("=== PILLAR 1: 33rd Atlas Family Asym_L12R4_zc4e1_zc11e9(2391) [Side A, HISTORIC FIRST Dormant-e9!] ===")
    z41 = ZC(4, 1)
    z119 = ZC(11, 9)
    tm33 = app(lam(app(lam(app(LC(12, 1), RC(4, 0))), z119)), z41)
    pw33, fs33, cells33 = extract_trace(tm33, 2391)
    nw33 = [inv_word(w) for w in pw33]
    assert len(pw33) == 809 and cells33 == 86 and ast_size(tm33) == 106
    rnet33 = verify_rational_net_parity(tm33, 2391)
    gs33_pre = graph_stats(pw33[:808], check_col=True)
    gs33_on = graph_stats(pw33[:809], check_col=True)
    assert gs33_pre["is_3col"] and not gs33_on["is_3col"] and not gs33_on["has_K4"] and gs33_on["is_4col"]
    peel33 = check_peeling(pw33)
    assert peel33["unpeeled"] == 0 and peel33["peeled"] == 190 and peel33["nkB"] == 268 and peel33["killers"] == 291

    a33 = CERTS["atlas33"]
    h7_33 = a33["h7"]
    pw33_set = set(pw33)
    nw33_set = set(nw33)
    assert len(h7_33["U"]) == 7 and len(h7_33["edges"]) == 11 and h7_33["tri"] == [0, 2, 6]
    assert all(tuple(h7_33["U"][i] + h7_33["V"][i]) in pw33_set for i in range(7))
    assert all(tuple(h7_33["U"][u] + h7_33["V"][v]) in nw33_set for u, v in h7_33["edges"])

    wfa33 = a33["wfa3"]
    wpe33, wne33, max_abs33, max_dig33, tot_muls33 = eval_wfa3_with_stats(wfa33, pw33, nw33)
    assert wpe33 == 0 and wne33 == 0 and max_abs33 == 637488744241431002087 and max_dig33 == 21
    m_pos1 = wfa33["custom"]["1"]
    m_neg1 = wfa33["custom"]["-1"]
    m2 = mat3_mul(m_neg1, m_neg1)
    m4 = mat3_mul(m2, m2)
    assert m4 == [1, 0, 0, 0, 1, 0, 0, 0, 1] and m2 != [1, 0, 0, 0, 1, 0, 0, 0, 1]

    nfa33 = a33["nfa4"]
    npe33, nne33 = eval_nfa4(nfa33, pw33, nw33)
    assert npe33 == 0 and nne33 == 0 and nfa33["init"] == 1 and nfa33["acc"] == 15
    assert len(nfa33["custom"]) == 72 and len(nfa33["full"]) == 315 and len(nfa33["zero"]) == 291

    results["pillar1_atlas33_AsymL12R4_zc4e1_zc11e9"] = {
        "family": "Asym_L12R4_zc4e1_zc11e9",
        "term_structure": "((L_12 x)(R_4 y))[x := zc4_e1, y := zc11_e9] (HISTORIC FIRST e9-containing dormant-e9 Side-A sharp onset!)",
        "cells": cells33,
        "ast_size": ast_size(tm33),
        "is_closed": True,
        "onset_step": 2391,
        "W_count": len(pw33),
        "total_unfiltered_words": 2 * len(pw33),
        "max_L": max(abs(x) for w in pw33 for x in w),
        "max_word_len": max(len(w) for w in pw33),
        "rational_net_parity": rnet33,
        "sharp_onset_pre_W808": gs33_pre,
        "sharp_onset_W809": gs33_on,
        "peeling": peel33,
        "h7_verts": 7,
        "h7_edges": 11,
        "h7_type": "Moser spindle M_7 (minimal 4-chromatic K_4-free graph)",
        "h7_directed_tri": h7_33["tri"],
        "wfa3_exact_int": {
            "pos_err": wpe33,
            "neg_err": wne33,
            "M_pos1": m_pos1,
            "M_neg1": m_neg1,
            "M_neg1_order4": True,
            "num_custom": len(wfa33["custom"]),
            "num_zero": len(wfa33["zero"]),
            "max_abs": max_abs33,
            "max_digits": max_dig33,
            "tot_mat_muls": tot_muls33,
        },
        "nfa4": {
            "init": nfa33["init"],
            "acc": nfa33["acc"],
            "custom": len(nfa33["custom"]),
            "contracted_from_custom": a33["nfa4_orig_custom"],
            "full": len(nfa33["full"]),
            "zero": len(nfa33["zero"]),
            "pos_err": npe33,
            "neg_err": nne33,
        },
        "exact_verdict": "Side A (r_K = 3 < 4 = r_+ = r_NFA) -- HISTORIC FIRST e9-containing dormant-e9 Side-A sharp onset!",
    }
    print(
        f"  [OK] Atlas #33 Asym_L12R4_zc4e1_zc11e9(2391): 0/1,618 WFA3 ({len(wfa33['custom'])} cust, 21d, M[-1]^4=I_3), "
        f"0/1,618 NFA4 ({len(nfa33['custom'])} cust), Rat diffs=0, H_7 7v/11e [{time.time()-T0:.2f}s]!"
    )

    # =========================================================================
    # PILLAR 2: Atlas #34 Cpl_R2L7_zc6e4(8109) [Side B, Coupled-Left-Square Active-e4 -> 55,726 > 55,000 Words!]
    # =========================================================================
    print("=== PILLAR 2: 34th Atlas Family Cpl_R2L7_zc6e4(8109) [Side B, Coupled-Left-Square Active-e4 -> 34/34 & 55,726 > 55,000 Words!] ===")
    tm34 = app(lam(app(RC(2, 0), LC(7, 0))), ZC(6, 4))
    pw34, fs34, cells34 = extract_trace(tm34, 8109)
    nw34 = [inv_word(w) for w in pw34]
    assert len(pw34) == 1718 and cells34 == 42 and ast_size(tm34) == 50
    rnet34 = verify_rational_net_parity(tm34, 8109)
    gs34_pre = graph_stats(pw34[:1081], check_col=True)
    gs34_h7 = graph_stats(pw34[:1082], check_col=True)
    gs34_obs = graph_stats(pw34[:1718], check_col=True)
    assert gs34_pre["is_3col"] and not gs34_h7["is_3col"] and not gs34_obs["has_K4"] and gs34_obs["is_4col"]
    delay34_w = 1718 - 1082
    delay34_st = fs34[1717] - fs34[1081]
    assert fs34[1081] == 5349 and fs34[1717] == 8109 and delay34_w == 636 and delay34_st == 2760

    a34 = CERTS["atlas34"]
    obs34_v = verify_obs_em(a34["obs_e4"], 4, pw34, nw34)
    assert obs34_v["mid"] == [1, 1, 1, 1, 1, 53, -48] and obs34_v["max_W_idx"] == 1717 and obs34_v["max_B_idx"] == 1357

    nfa34 = a34["nfa4"]
    npe34, nne34 = eval_nfa4(nfa34, pw34, nw34)
    assert npe34 == 0 and nne34 == 0 and nfa34["init"] == 1 and nfa34["acc"] == 3
    assert len(nfa34["custom"]) == 170 and len(nfa34["full"]) == 1141 and len(nfa34["zero"]) == 1043

    results["pillar2_atlas34_CplR2L7_zc6e4"] = {
        "family": "Cpl_R2L7_zc6e4",
        "term_structure": "(lam x. (R_2 x)(L_7 x)) zc6_e4 (coupled-left-square active-e4 closed zero-Church Side-B closure)",
        "cells": cells34,
        "ast_size": ast_size(tm34),
        "is_closed": True,
        "h7_onset_step": fs34[1081],
        "h7_onset_W": 1082,
        "obs_activation_step": 8109,
        "W_count": len(pw34),
        "total_unfiltered_words": 2 * len(pw34),
        "e4_delay_law": {"delta_W": delay34_w, "delta_steps": delay34_st},
        "max_L": max(abs(x) for w in pw34 for x in w),
        "max_word_len": max(len(w) for w in pw34),
        "rational_net_parity": rnet34,
        "graph_at_W1081_preH7": gs34_pre,
        "graph_at_W1082_H7": gs34_h7,
        "graph_at_W1718_obsE4": gs34_obs,
        "obs_e4_witness": obs34_v,
        "nfa4": {
            "init": nfa34["init"],
            "acc": nfa34["acc"],
            "custom": len(nfa34["custom"]),
            "contracted_from_custom": a34["nfa4_orig_custom"],
            "full": len(nfa34["full"]),
            "zero": len(nfa34["zero"]),
            "pos_err": npe34,
            "neg_err": nne34,
        },
        "exact_verdict": "Side B (omega = 3 < 4 = r_K = r_+ = r_NFA) -- coupled-left-square active-e4 (1^5, m=4) closure, all-time record 3,436w, completes 34/34 Atlas & SMASHES 55,000 unfiltered words (55,726 total)!",
    }
    print(
        f"  [OK] Atlas #34 Cpl_R2L7_zc6e4(8109): 1^5 obs 28/28, +636w/+2,760st lag, has_K4=False (omega=3), "
        f"0/3,436 NFA4 ({len(nfa34['custom'])} cust), Rat diffs=0 [{time.time()-T0:.2f}s]!"
    )

    # =========================================================================
    # COMPLETE 34 / 34 GLOBAL UNFILTERED ATLAS REGISTRY & e1..e9 TAXONOMY
    # =========================================================================
    atlas34 = [
        {"idx": 1, "name": "ZeroC_k4_d5_e1", "cells": 30, "ast": 36, "step": 1456, "W": 496, "words_2W": 992, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "57E"},
        {"idx": 2, "name": "utNestLK4D5E1", "cells": 32, "ast": 39, "step": 1464, "W": 499, "words_2W": 998, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "53E/56E"},
        {"idx": 3, "name": "utNestLK4D6E1", "cells": 34, "ast": 41, "step": 1715, "W": 625, "words_2W": 1250, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "56E"},
        {"idx": 4, "name": "Cpl_XL5_n4e1", "cells": 34, "ast": 41, "step": 1497, "W": 512, "words_2W": 1024, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "54E"},
        {"idx": 5, "name": "Cpl_H7jK1_ZeroC4e1", "cells": 38, "ast": 44, "step": 1890, "W": 662, "words_2W": 1324, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "60E"},
        {"idx": 6, "name": "Cpl_H7jK1_n4e1", "cells": 40, "ast": 47, "step": 1959, "W": 691, "words_2W": 1382, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "56E-58E"},
        {"idx": 7, "name": "Cpl_H7jK1_IterMyc_n4e1", "cells": 50, "ast": 57, "step": 1830, "W": 594, "words_2W": 1188, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "61E"},
        {"idx": 8, "name": "DblZeroC_k4e1_k5e1", "cells": 62, "ast": 76, "step": 1864, "W": 587, "words_2W": 1174, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "62E"},
        {"idx": 9, "name": "Cpl_3way_L5R3_B3_N5", "cells": 64, "ast": 79, "step": 2772, "W": 908, "words_2W": 1816, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "59E"},
        {"idx": 10, "name": "Cpl_n4e1_n5e1", "cells": 66, "ast": 82, "step": 1998, "W": 624, "words_2W": 1248, "onset_regime": "pure-e1", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "57E/58E"},
        {"idx": 11, "name": "Asym_L6R4_n4e1_n4e2", "cells": 64, "ast": 79, "step": 2512, "W": 900, "words_2W": 1800, "onset_regime": "dormant-e2", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "63E"},
        {"idx": 12, "name": "Asym_L6R4_zc4e1_zc5e3", "cells": 62, "ast": 76, "step": 2513, "W": 860, "words_2W": 1720, "onset_regime": "dormant-e3", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "64E"},
        {"idx": 13, "name": "Asym_L7R4_zc4e1_zc6e4", "cells": 67, "ast": 81, "step": 2203, "W": 782, "words_2W": 1564, "onset_regime": "dormant-e4", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "65E"},
        {"idx": 14, "name": "Asym_L8R4_zc4e1_zc7e5", "cells": 70, "ast": 86, "step": 2237, "W": 787, "words_2W": 1574, "onset_regime": "dormant-e5", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "66E"},
        {"idx": 15, "name": "Asym_L9R4_zc4e1_zc8e6", "cells": 74, "ast": 91, "step": 2259, "W": 791, "words_2W": 1582, "onset_regime": "dormant-e6", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "67E2"},
        {"idx": 16, "name": "Asym_L10R4_zc4e1_zc9e7", "cells": 78, "ast": 96, "step": 2303, "W": 797, "words_2W": 1594, "onset_regime": "dormant-e7", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "68E2"},
        {"idx": 17, "name": "Asym_L11R4_zc4e1_zc10e8", "cells": 82, "ast": 101, "step": 2347, "W": 803, "words_2W": 1606, "onset_regime": "dormant-e8", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "69E1"},
        {"idx": 18, "name": "Asym_L12R4_zc4e1_zc11e9", "cells": 86, "ast": 106, "step": 2391, "W": 809, "words_2W": 1618, "onset_regime": "dormant-e9", "r_K": 3, "r_NFA": 4, "side": "Side A", "sprint": "70E1"},
        {"idx": 19, "name": "utNestLK4D5E2", "cells": 32, "ast": 39, "step": 1681, "W": 475, "words_2W": 950, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "55E/56E"},
        {"idx": 20, "name": "Cpl_XL5_n4e2", "cells": 34, "ast": 41, "step": 1714, "W": 488, "words_2W": 976, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "55E"},
        {"idx": 21, "name": "Cpl_L5R2_n4e2", "cells": 36, "ast": 43, "step": 1794, "W": 510, "words_2W": 1020, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "55E"},
        {"idx": 22, "name": "Cpl_H7jK1_ZeroC4e2", "cells": 38, "ast": 44, "step": 1996, "W": 565, "words_2W": 1130, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "60E"},
        {"idx": 23, "name": "Cpl_H7jK1_n4e2", "cells": 40, "ast": 47, "step": 2079, "W": 594, "words_2W": 1188, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "58E"},
        {"idx": 24, "name": "DblZeroC_k4e1_k4e2", "cells": 60, "ast": 73, "step": 2609, "W": 781, "words_2W": 1562, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "61E"},
        {"idx": 25, "name": "DblZeroC_k5e1_k4e2", "cells": 62, "ast": 76, "step": 2053, "W": 586, "words_2W": 1172, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "62E"},
        {"idx": 26, "name": "DblH7_n4e1_n4e2", "cells": 64, "ast": 79, "step": 2693, "W": 810, "words_2W": 1620, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "59E"},
        {"idx": 27, "name": "Asym_R4L6_n4e1_n4e2", "cells": 64, "ast": 79, "step": 2094, "W": 582, "words_2W": 1164, "onset_regime": "active-e2", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "63E"},
        {"idx": 28, "name": "Asym_R4L6_zc4e1_zc5e3", "cells": 62, "ast": 76, "step": 4031, "W": 944, "words_2W": 1888, "onset_regime": "active-e3", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "64E"},
        {"idx": 29, "name": "ZeroC_k5_d6_e3", "cells": 34, "ast": 41, "step": 3435, "W": 832, "words_2W": 1664, "onset_regime": "active-e3", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "66E"},
        {"idx": 30, "name": "Asym_R4L7_zc4e1_zc6e4", "cells": 67, "ast": 81, "step": 7817, "W": 1640, "words_2W": 3280, "onset_regime": "active-e4", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "65E"},
        {"idx": 31, "name": "ZeroC_k6_d7_e4", "cells": 38, "ast": 46, "step": 6734, "W": 1468, "words_2W": 2936, "onset_regime": "active-e4", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "67E2"},
        {"idx": 32, "name": "Cpl_L7R2_zc6e4", "cells": 42, "ast": 50, "step": 7421, "W": 1631, "words_2W": 3262, "onset_regime": "active-e4", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "68E2"},
        {"idx": 33, "name": "Cpl_XL7_zc6e4", "cells": 40, "ast": 48, "step": 7075, "W": 1512, "words_2W": 3024, "onset_regime": "active-e4", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "69E1"},
        {"idx": 34, "name": "Cpl_R2L7_zc6e4", "cells": 42, "ast": 50, "step": 8109, "W": 1718, "words_2W": 3436, "onset_regime": "active-e4", "r_K": 4, "r_NFA": 4, "side": "Side B", "sprint": "70E1"},
    ]
    tot_W = sum(f["W"] for f in atlas34)
    tot_words = sum(f["words_2W"] for f in atlas34)
    assert len(atlas34) == 34 and tot_W == 27863 and tot_words == 55726 and tot_words >= 55000
    assert sum(1 for f in atlas34 if f["side"] == "Side A") == 18
    assert sum(1 for f in atlas34 if f["side"] == "Side B") == 16

    taxonomy_e1_e9 = {}
    for regime in ("pure-e1", "dormant-e2", "dormant-e3", "dormant-e4", "dormant-e5", "dormant-e6", "dormant-e7", "dormant-e8", "dormant-e9", "active-e2", "active-e3", "active-e4"):
        fams = [f for f in atlas34 if f["onset_regime"] == regime]
        taxonomy_e1_e9[regime] = {
            "count": len(fams),
            "side": fams[0]["side"],
            "total_W_pos": sum(f["W"] for f in fams),
            "total_unfiltered_words": sum(f["words_2W"] for f in fams),
            "families": [f["name"] for f in fams],
        }
    taxonomy_e1_e9["active-e5_K4_overtake_boundary"] = {
        "count": 0,
        "atlas_status": "Excluded from K_4-free Side B; machine-proved in Sprint 67E2 (E5K4OvertakeClosure.lean)",
        "representative": "ZeroC_k7_d8_e5(12161) -- pre-1^6 K_4 at W=1,859 (st=9,637) overtakes 1^6 at W=2,412 (st=12,161) by +553w / +2,524st",
    }

    results["atlas34_registry"] = {
        "total_families": 34,
        "side_A_count": 18,
        "side_B_count": 16,
        "total_W_pos": tot_W,
        "total_unfiltered_words": tot_words,
        "milestone_55000_exceeded_by": tot_words - 55000,
        "exponents_covered": ["e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"],
        "dichotomy_law": "18/18 pure-e1/dormant-e2..e9 onset = Side A (r_K=3 < 4=r_+=r_NFA), 16/16 active-e2..e4 K_4-free onset = Side B (omega=3 < 4=r_K=r_+=r_NFA), ZERO exceptions! At m=5 (e5), K_4 overtakes 1^6 before activation.",
        "taxonomy_e1_e9": taxonomy_e1_e9,
        "families": atlas34,
    }

    # Strict 16-token Lean 4.24.0 hygiene (code + comments -> rawForb == 0) + .olean + ZERO Classical.choice!
    hyg = {}
    for fn in ("Atlas33SideAClosure.lean", "Atlas34SideBClosure.lean"):
        fp = HERE / fn
        txt = fp.read_text(encoding="utf-8")
        hits = []
        for tok in FORBIDDEN:
            for m in re.finditer(re.escape(tok), txt, flags=re.IGNORECASE):
                hits.append((tok, txt.count("\n", 0, m.start()) + 1))
        assert len(hits) == 0, f"Forbidden hits in {fn}: {hits}"
        olean_ok = (HERE / fn.replace(".lean", ".olean")).exists()
        assert olean_ok, f"Missing .olean for {fn}"
        pub_thms = len(re.findall(r"^theorem\s", txt, re.M))
        priv_thms = len(re.findall(r"^private theorem\s", txt, re.M))
        hyg[fn] = {
            "lines": len(txt.splitlines()),
            "bytes": fp.stat().st_size,
            "theorems_pub": pub_thms,
            "theorems_priv": priv_thms,
            "theorems_total": pub_thms + priv_thms,
            "olean_exists": olean_ok,
            "rawForb": 0,
            "codeForb": 0,
        }
    results["lean_hygiene"] = hyg

    ax_txt = (HERE / "axiom_audit_output.txt").read_text(encoding="utf-8")
    req_theorems = (
        "Track70E1Atlas33SideA.utAsymL12R4Zc4E1Zc11E9_isClosed",
        "Track70E1Atlas33SideA.utAsymL12R4Zc4E1Zc11E9_astSize",
        "Track70E1Atlas33SideA.theorem_Atlas33_Mneg1_order4",
        "Track70E1Atlas33SideA.atlas33H7_not_3_colorable",
        "Track70E1Atlas33SideA.theorem_decNfa_compiles_to_nonneg",
        "Track70E1Atlas33SideA.theorem_nonneg_promise_ge_chromatic_dn",
        "Track70E1Atlas33SideA.theorem_nfa_promise_ge_chromatic",
        "Track70E1Atlas33SideA.theorem_Atlas33H7_universal_lower_bounds",
        "Track70E1Atlas33SideA.theorem_Atlas33_AsymL12R4Zc4E1Zc11E9_exact_rK_3_vs_rplus_rNFA_4",
        "Track70E1Atlas34SideB.utCplR2L7Zc6E4_isClosed",
        "Track70E1Atlas34SideB.utCplR2L7Zc6E4_astSize",
        "Track70E1Atlas34SideB.theorem_decNfa_compiles_to_nonneg",
        "Track70E1Atlas34SideB.theorem_general_em_3factor_obs_forces_rK_ge_4_every_field",
        "Track70E1Atlas34SideB.theorem_general_em_3factor_obs_forces_nfa_ge_4",
        "Track70E1Atlas34SideB.theorem_general_em_3factor_obs_forces_all_ranks_ge_4",
        "Track70E1Atlas34SideB.theorem_universal_dormant_vs_active_em_dichotomy",
        "Track70E1Atlas34SideB.atlas34NFA4_certifies",
        "Track70E1Atlas34SideB.theorem_Atlas34_CplR2L7Zc6E4_rK_ge_4_every_field",
        "Track70E1Atlas34SideB.theorem_Atlas34_CplR2L7Zc6E4_exact_rK_rplus_rNFA_4",
    )
    for req in req_theorems:
        assert req in ax_txt, f"Missing theorem in axiom_audit_output.txt: {req}"
    assert "sorryAx" not in ax_txt and "ofReduceBool" not in ax_txt and "trustCompiler" not in ax_txt
    assert "Classical.choice" not in ax_txt, "Unexpected Classical.choice in axiom_audit_output.txt!"
    zero_ax_cnt = ax_txt.count("does not depend on any axioms")
    propext_quot_cnt = ax_txt.count("depends on axioms:")
    assert zero_ax_cnt == 5 and propext_quot_cnt == 14 and zero_ax_cnt + propext_quot_cnt == len(req_theorems)
    results["axiom_audit_clean"] = {
        "verified_theorems": len(req_theorems),
        "zero_axiom_theorems": zero_ax_cnt,
        "propext_quot_only_theorems": propext_quot_cnt,
        "classical_choice_count": 0,
        "sorryAx_count": 0,
        "ofReduceBool_count": 0,
        "trustCompiler_count": 0,
        "constructive_propext_quot_only": True,
    }
    results["elapsed_s"] = round(time.time() - T0, 2)
    assert results["elapsed_s"] < 55.0, f"Audit exceeded 55s cap: {results['elapsed_s']}s"

    out_json = HERE / "atlas33_34_results.json"
    out_json.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"=== SPRINT 70E1 LIVE AUDIT COMPLETE: EXIT=0 in {results['elapsed_s']:.2f}s (< 55.0s)! ===")
    print(
        f"  Atlas: 34/34 (18 Side A + 16 Side B), {tot_words:,} unfiltered words (> 55,000 MILESTONE!!, e1..e9)! "
        f"rawForb = 0 & Classical.choice = 0 on 19/19 theorems!"
    )
    print(f"  Saved {out_json}")


if __name__ == "__main__":
    main()
