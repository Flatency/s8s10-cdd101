// =============================================================================
// Candidate 101 (`s8s10-cdd101`) -- Sprint 47 Track 47F
// `in4in_cpu_ref.hpp`: Lambda AST, BLC/Named Parsers, Canonical Benchmarks
//                      (incl. DoubleConj_m, Min_B68F0_Lin, AltB68B0101_S1, Tower, RackTest),
//                      S8S10 Compiler, Readback, Zero-Leak Audit & CPU Golden Ref (v0.4)
// =============================================================================
#pragma once

#include "in4in_l0_kernel.cuh"
#include <algorithm>
#include <cctype>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace in4in {

// =============================================================================
// Lambda-Term Arena, BLC Parser/Serializer, Named Parser & Alpha-Eq
// =============================================================================

enum class TermKind : uint8_t { Var = 0, Lam = 1, App = 2 };

struct TermNode {
    TermKind kind;
    uint32_t a; // var index, lam body, or app func
    uint32_t b; // app arg
};

struct TermArena {
    std::vector<TermNode> nodes;

    uint32_t mk_var(uint32_t idx) {
        uint32_t id = static_cast<uint32_t>(nodes.size());
        nodes.push_back(TermNode{TermKind::Var, idx, 0u});
        return id;
    }
    uint32_t mk_lam(uint32_t body) {
        uint32_t id = static_cast<uint32_t>(nodes.size());
        nodes.push_back(TermNode{TermKind::Lam, body, 0u});
        return id;
    }
    uint32_t mk_app(uint32_t f, uint32_t a) {
        uint32_t id = static_cast<uint32_t>(nodes.size());
        nodes.push_back(TermNode{TermKind::App, f, a});
        return id;
    }
    uint32_t mk_church(size_t n) {
        uint32_t cur = mk_var(0u);
        for (size_t i = 0; i < n; ++i) {
            uint32_t f = mk_var(1u);
            cur = mk_app(f, cur);
        }
        return mk_lam(mk_lam(cur));
    }

    static bool parse_blc(const std::string& bits, TermArena& arena, uint32_t& root_out) {
        arena.nodes.clear();
        enum Frame { FParse, FLam, FApp };
        std::vector<Frame> stk = {FParse};
        std::vector<uint32_t> res;
        size_t pos = 0, n = bits.size();
        while (!stk.empty()) {
            Frame f = stk.back();
            stk.pop_back();
            if (f == FParse) {
                if (pos >= n) return false;
                if (bits[pos] == '0') {
                    if (pos + 1 >= n) return false;
                    if (bits[pos + 1] == '0') {
                        pos += 2;
                        stk.push_back(FLam);
                        stk.push_back(FParse);
                    } else if (bits[pos + 1] == '1') {
                        pos += 2;
                        stk.push_back(FApp);
                        stk.push_back(FParse);
                        stk.push_back(FParse);
                    } else return false;
                } else if (bits[pos] == '1') {
                    size_t st = pos;
                    while (pos < n && bits[pos] == '1') ++pos;
                    if (pos >= n || bits[pos] != '0') return false;
                    uint32_t idx = static_cast<uint32_t>(pos - st - 1);
                    ++pos;
                    res.push_back(arena.mk_var(idx));
                } else return false;
            } else if (f == FLam) {
                uint32_t body = res.back(); res.pop_back();
                res.push_back(arena.mk_lam(body));
            } else {
                uint32_t arg = res.back(); res.pop_back();
                uint32_t fn = res.back(); res.pop_back();
                res.push_back(arena.mk_app(fn, arg));
            }
        }
        if (pos != n || res.size() != 1) return false;
        root_out = res.back();
        return true;
    }

    std::string to_blc(uint32_t root) const {
        std::string out;
        std::vector<uint32_t> stk = {root};
        while (!stk.empty()) {
            uint32_t id = stk.back();
            stk.pop_back();
            const TermNode& nd = nodes[id];
            if (nd.kind == TermKind::Var) {
                out.append(static_cast<size_t>(nd.a) + 1, '1');
                out.push_back('0');
            } else if (nd.kind == TermKind::Lam) {
                out.append("00");
                stk.push_back(nd.a);
            } else {
                out.append("01");
                stk.push_back(nd.b);
                stk.push_back(nd.a);
            }
        }
        return out;
    }

    static std::vector<std::string> tokenize_named(const std::string& src) {
        std::vector<std::string> toks;
        size_t i = 0, n = src.size();
        while (i < n) {
            unsigned char c = static_cast<unsigned char>(src[i]);
            if (std::isspace(c)) {
                ++i;
            } else if (c == '(' || c == ')' || c == '.') {
                toks.emplace_back(1, static_cast<char>(c));
                ++i;
            } else if (c == '\\') {
                toks.emplace_back("\\");
                ++i;
            } else if (c == 0xCE && (i + 1 < n) && static_cast<unsigned char>(src[i + 1]) == 0xBB) {
                // UTF-8 lambda (0xCE 0xBB)
                toks.emplace_back("\\");
                i += 2;
            } else if (std::isalnum(c) || c == '_' || c == '\'') {
                size_t st = i++;
                while (i < n) {
                    unsigned char d = static_cast<unsigned char>(src[i]);
                    if (std::isalnum(d) || d == '_' || d == '\'') ++i;
                    else break;
                }
                toks.push_back(src.substr(st, i - st));
            } else {
                ++i;
            }
        }
        return toks;
    }

    struct NamedParser {
        const std::vector<std::string>& toks;
        size_t pos;
        TermArena& arena;
        const std::unordered_map<std::string, uint32_t>& macros;

        bool has() const { return pos < toks.size(); }
        const std::string& peek() const { return toks[pos]; }

        uint32_t parse_expr(std::vector<std::string>& binders) {
            if (has() && peek() == "\\") {
                ++pos;
                std::vector<std::string> vars;
                while (has() && peek() != "." && peek() != "(" && peek() != ")" && peek() != "\\") {
                    vars.push_back(toks[pos++]);
                }
                if (has() && peek() == ".") ++pos;
                for (const auto& v : vars) binders.push_back(v);
                uint32_t body = parse_expr(binders);
                for (size_t i = 0; i < vars.size(); ++i) {
                    binders.pop_back();
                    body = arena.mk_lam(body);
                }
                return body;
            }
            return parse_app(binders);
        }

        uint32_t parse_app(std::vector<std::string>& binders) {
            std::vector<uint32_t> items;
            while (has() && peek() != ")") {
                if (peek() == "\\") {
                    items.push_back(parse_expr(binders));
                    break;
                }
                items.push_back(parse_atom(binders));
            }
            uint32_t res = items[0];
            for (size_t i = 1; i < items.size(); ++i) res = arena.mk_app(res, items[i]);
            return res;
        }

        uint32_t parse_atom(std::vector<std::string>& binders) {
            if (peek() == "(") {
                ++pos;
                uint32_t inner = parse_expr(binders);
                if (has() && peek() == ")") ++pos;
                return inner;
            }
            std::string name = toks[pos++];
            for (int i = static_cast<int>(binders.size()) - 1; i >= 0; --i) {
                if (binders[static_cast<size_t>(i)] == name) {
                    return arena.mk_var(static_cast<uint32_t>(binders.size() - 1u - static_cast<size_t>(i)));
                }
            }
            auto it = macros.find(name);
            if (it != macros.end()) return it->second;
            fprintf(stderr, "Unbound variable: %s\n", name.c_str());
            exit(1);
        }
    };

    uint32_t parse_named(const std::string& src, const std::unordered_map<std::string, uint32_t>& macros) {
        auto toks = tokenize_named(src);
        NamedParser p{toks, 0, *this, macros};
        std::vector<std::string> binders;
        return p.parse_expr(binders);
    }

    size_t ast_size(uint32_t root) const {
        std::vector<uint32_t> stk = {root};
        size_t count = 0;
        while (!stk.empty()) {
            uint32_t id = stk.back();
            stk.pop_back();
            ++count;
            const TermNode& nd = nodes[id];
            if (nd.kind == TermKind::Lam) {
                stk.push_back(nd.a);
            } else if (nd.kind == TermKind::App) {
                stk.push_back(nd.b);
                stk.push_back(nd.a);
            }
        }
        return count;
    }

    // Track 70J1 (`v16`): Exact maximum lambda-binding depth `d_max(t)` for Potential-Band Conservation!
    uint32_t lam_depth(uint32_t root) const {
        uint32_t max_d = 0u;
        std::vector<std::pair<uint32_t, uint32_t>> stk;
        stk.reserve(64);
        stk.push_back({root, 0u});
        while (!stk.empty()) {
            uint32_t id = stk.back().first;
            uint32_t d  = stk.back().second;
            stk.pop_back();
            if (d > max_d) max_d = d;
            const TermNode& nd = nodes[id];
            if (nd.kind == TermKind::Lam) {
                stk.push_back({nd.a, d + 1u});
            } else if (nd.kind == TermKind::App) {
                stk.push_back({nd.b, d});
                stk.push_back({nd.a, d});
            }
        }
        return max_d;
    }

    // Strictly O(N) iterative post-order pass computing statically closed Lam subterms
    // (exact port of Rust `v0.8.9` `TermArena::compute_boxable_lams`!)
    std::vector<uint8_t> compute_boxable_lams(uint32_t root, bool nf_only = false) const {
        size_t n = nodes.size();
        std::vector<int32_t> req(n, INT32_MIN);
        std::vector<uint8_t> nf_ok(n, 0u);
        std::vector<uint8_t> boxable(n, 0u);
        std::vector<std::pair<uint32_t, uint8_t>> stk;
        stk.reserve(64);
        stk.push_back({root, static_cast<uint8_t>(0)});
        while (!stk.empty()) {
            uint32_t tid = stk.back().first;
            uint8_t  vis = stk.back().second;
            stk.pop_back();
            if (req[tid] != INT32_MIN) continue;
            const TermNode& nd = nodes[tid];
            if (vis == 0u) {
                stk.push_back({tid, static_cast<uint8_t>(1)});
                if (nd.kind == TermKind::Lam) {
                    if (req[nd.a] == INT32_MIN) stk.push_back({nd.a, static_cast<uint8_t>(0)});
                } else if (nd.kind == TermKind::App) {
                    if (req[nd.b] == INT32_MIN) stk.push_back({nd.b, static_cast<uint8_t>(0)});
                    if (req[nd.a] == INT32_MIN) stk.push_back({nd.a, static_cast<uint8_t>(0)});
                }
            } else {
                if (nd.kind == TermKind::Var) {
                    req[tid] = static_cast<int32_t>(nd.a);
                    nf_ok[tid] = 1u;
                } else if (nd.kind == TermKind::Lam) {
                    int32_t r = req[nd.a];
                    int32_t nr = (r >= 0) ? (r - 1) : -1;
                    req[tid] = nr;
                    nf_ok[tid] = nf_ok[nd.a];
                    if (nr < 0 && (!nf_only || nf_ok[tid] != 0u)) {
                        boxable[tid] = 1u;
                    }
                } else {
                    int32_t rf = req[nd.a];
                    int32_t ra = req[nd.b];
                    req[tid] = (rf > ra) ? rf : ra;
                    bool fn_is_lam = (nodes[nd.a].kind == TermKind::Lam);
                    nf_ok[tid] = (!fn_is_lam && nf_ok[nd.a] != 0u && nf_ok[nd.b] != 0u) ? 1u : 0u;
                }
            }
        }
        return boxable;
    }
};

// =============================================================================
// Canonical Non-EAL & `tests_eal` Benchmark Builders (Exact Match to benchmarks.rs)
// =============================================================================

struct EalTestCase {
    std::string label;
    std::string source_blc;
    std::string normal_blc;
};

inline std::vector<EalTestCase> load_tests_eal_file(const std::string& path) {
    std::vector<EalTestCase> out;
    std::ifstream ifs(path);
    if (!ifs.is_open()) return out;
    std::string line;
    while (std::getline(ifs, line)) {
        while (!line.empty() && (line.back() == '\r' || line.back() == '\n' || line.back() == ' ')) line.pop_back();
        if (line.empty()) continue;
        size_t dash = line.rfind(" - ");
        if (dash == std::string::npos) continue;
        std::string normal = line.substr(dash + 3);
        while (!normal.empty() && normal.front() == ' ') normal.erase(normal.begin());
        std::string left = line.substr(0, dash);
        while (!left.empty() && left.back() == ' ') left.pop_back();
        size_t colon = left.rfind(':');
        if (colon == std::string::npos) continue;
        std::string label = left.substr(0, colon);
        std::string src = left.substr(colon + 1);
        while (!src.empty() && src.front() == ' ') src.erase(src.begin());
        out.push_back(EalTestCase{label, src, normal});
    }
    return out;
}

inline uint32_t make_c2_c2(TermArena& arena) {
    uint32_t c2a = arena.mk_church(2);
    uint32_t c2b = arena.mk_church(2);
    return arena.mk_app(c2a, c2b);
}

inline uint32_t make_dist_k(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty;
    std::string body = "((\\v2.\\v3.\\v4.v2 (v3 v4)) v0 v0 "
        "((\\v2.v2 ((\\v3.v3 (\\v4.(\\v5.\\v6.v5 (\\v7.v5 (v7 v6))) v2 (v1 v4))) (v0 v2))) (v0 v1)))";
    for (size_t i = 0; i < k; ++i) body = "(v0 " + body + ")";
    std::string s = "(\\v0.\\v1." + body + ") (\\v0.\\v1.\\v2.v0 (v0 v1) (\\v3.v0 v2 v3)) (\\v0.\\v1.v0 v1) "
                    "(\\v0.(\\v1.\\v2.v1 (v1 (v1 v2))) (v0 (v0 v0)) v0)";
    return arena.parse_named(s, empty);
}

inline uint32_t make_rc2_not_c2g(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty;
    uint32_t c2 = arena.mk_church(2);
    uint32_t not_lin = arena.parse_named("\\p x0 x1. p x1 x0", empty);
    uint32_t p_mix = arena.parse_named("\\a b. a (b a)", empty);
    uint32_t x_self = arena.parse_named("\\x. x x", empty);
    uint32_t cur = not_lin;
    for (size_t i = 0; i < k; ++i) {
        cur = arena.mk_app(arena.mk_church(2), cur);
    }
    uint32_t a1 = arena.mk_app(cur, p_mix);
    uint32_t a2 = arena.mk_app(c2, a1);
    return arena.mk_app(a2, x_self);
}

inline uint32_t make_sq_alt_f0f1(TermArena& arena, size_t d) {
    std::unordered_map<std::string, uint32_t> empty, env;
    env["F0"]   = arena.parse_named("\\f x y. (\\g. g (g x) (\\z. g y z)) (\\a b. f a b)", empty);
    env["F1"]   = arena.parse_named("\\f x y. (\\g. g (\\z. g x z) (g y)) (\\a b. f a b)", empty);
    env["BASE"] = arena.parse_named("\\a b. a b", empty);
    env["C2"]   = arena.mk_church(2);
    std::string s = "h" + std::to_string(d) + " BASE C2 C2";
    for (size_t i = d; i >= 1; --i) {
        s = "(\\h" + std::to_string(i) + ". " + s + ") (\\f. h" + std::to_string(i - 1) +
            " (F1 (h" + std::to_string(i - 1) + " f)))";
    }
    s = "(\\h0. " + s + ") F0";
    return arena.parse_named(s, env);
}

inline uint32_t make_comm4_sq(TermArena& arena, size_t d) {
    std::unordered_map<std::string, uint32_t> empty, env;
    env["BASE2"] = arena.parse_named("\\a b. a b", empty);
    env["C2"]    = arena.mk_church(2);
    env["F0"]    = arena.parse_named("\\f x y. (\\g. g (g x) (\\z. g y z)) (\\a b. f a b)", empty);
    env["F1"]    = arena.parse_named("\\f x y. (\\g. g (\\z. g x z) (g y)) (\\a b. f a b)", empty);
    env["F2"]    = arena.parse_named("\\f x y. (\\g. g (g (\\z. x z)) (\\w. g y w)) (\\a b. f a b)", empty);
    env["F3"]    = arena.parse_named("\\f x y. (\\g. g (\\z. g x z) (\\w. g (g y) w)) (\\a b. f a b)", empty);
    std::string s = "h" + std::to_string(d) + " BASE2 C2 C2";
    for (size_t i = d; i >= 1; --i) {
        std::string p = std::to_string(i - 1);
        s = "(\\h" + std::to_string(i) + ". " + s + ") (\\f. F0 (h" + p + " (F1 (h" + p +
            " (F2 (h" + p + " (F3 (h" + p + " f))))))))";
    }
    s = "(\\h0. " + s + ") F0";
    return arena.parse_named(s, env);
}

inline uint32_t make_fc_4step(TermArena& arena, size_t r) {
    std::unordered_map<std::string, uint32_t> empty, env;
    env["BASE"] = arena.parse_named("\\a b. a b", empty);
    env["C2"]   = arena.mk_church(2);
    std::string c2r_f = "f";
    for (size_t i = 0; i < r; ++i) c2r_f = "(C2 " + c2r_f + ")";
    env["FC"] = arena.parse_named("\\f x y. f (" + c2r_f + " x) (\\z. f y z)", env);
    return arena.parse_named("FC (FC (FC (FC BASE))) C2 C2", env);
}

inline uint32_t make_omega(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> empty;
    return arena.parse_named("(\\x. x x) (\\y. y y)", empty);
}

inline std::string make_bb_src(const std::string& bstr) {
    std::string left = "(\\a. f a)";
    std::string right = "((\\u. \\q. q) (\\r. r))";
    for (char ch : bstr) {
        left = "(I5 " + left + ")";
        std::string gad = (ch == '0') ? "I4" : "I5";
        right = "(" + gad + " " + right + ")";
    }
    return "(\\f. " + left + " " + right + ")";
}

inline std::string make_bb68_arg_src(const std::string& bstr, const std::string& payload) {
    std::string left = "(\\a. f a)";
    std::string right = "((\\u. " + payload + ") (\\r. r))";
    for (char ch : bstr) {
        left = "(I8 " + left + ")";
        std::string gad = (ch == '0') ? "I6" : "I8";
        right = "(" + gad + " " + right + ")";
    }
    return "(\\f. " + left + " " + right + ")";
}

inline std::unordered_map<std::string, uint32_t> build_double_conj_env(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> empty, env;
    env["I"]     = arena.parse_named("\\z. z", empty);
    env["C2"]    = arena.mk_church(2);
    env["C3"]    = arena.mk_church(3);
    env["BASE2"] = arena.parse_named("\\a b. a b", empty);
    env["I4"]    = arena.parse_named("(\\tA tB. \\x. tA (tB x (\\u. u)) (\\v. v)) (\\x. (\\g a. g a) (\\y. x)) (\\x. (\\g a. (\\h. h a) g) (\\y. x))", empty);
    env["I5"]    = arena.parse_named("(\\tA tB. \\x. tB (tA x (\\u. u)) (\\v. v)) (\\x. (\\g a. g a) (\\y. x)) (\\x. (\\g a. (\\h. h a) g) (\\y. x))", empty);
    env["I6"]    = arena.parse_named("(\\t. \\x. t (t x (\\u. u)) (\\v. v)) (\\x. (\\g a. g a) (\\y. x))", empty);
    env["I8"]    = arena.parse_named("(\\f. \\x. f (f x)) ((\\t. \\x. t x (\\u. u)) (\\x. (\\g a. g a) (\\y. x)))", empty);
    env["F0"]    = arena.parse_named("\\f x y. (\\g. g (g x) (\\z. g y z)) (\\a b. f a b)", empty);
    env["F1"]    = arena.parse_named("\\f x y. (\\g. g (\\z. g x z) (g y)) (\\a b. f a b)", empty);
    env["F2"]    = arena.parse_named("\\f x y. (\\g. g (g (\\z. x z)) (\\w. g y w)) (\\a b. f a b)", empty);
    env["F3"]    = arena.parse_named("\\f x y. (\\g. g (\\z. g x z) (\\w. g (g y) w)) (\\a b. f a b)", empty);
    env["B01"]    = arena.parse_named(make_bb_src("01"), env);
    env["B0101"]  = arena.parse_named(make_bb_src("0101"), env);
    env["B68"]    = arena.parse_named(make_bb68_arg_src("0", "\\q. q"), env);
    env["B68_01"] = arena.parse_named(make_bb68_arg_src("01", "\\q. q"), env);
    env["BBASE2"] = arena.parse_named(make_bb68_arg_src("0", "BASE2") + " (\\z. z)", env);
    return env;
}

inline uint32_t make_double_conj_m(TermArena& arena, size_t alt_m) {
    auto env = build_double_conj_env(arena);
    std::string body = "f";
    for (size_t i = 0; i < alt_m; ++i) {
        body = "A (B (" + body + "))";
    }
    std::string src = "(\\A B. (\\H. H (H BBASE2) C3 C2) (\\f. " + body +
                      ")) (\\f. B68 (F0 (B0101 (F1 f)))) (\\f. B68_01 (F2 (B01 (F3 f))))";
    return arena.parse_named(src, env);
}

inline uint32_t make_min_b68f0_lin(TermArena& arena, size_t k) {
    auto env = build_double_conj_env(arena);
    std::string body = "I";
    for (size_t i = 0; i < k; ++i) {
        body = "A (" + body + ")";
    }
    std::string src = "(\\A. (" + body + ") C3 C2) (\\f. B68 (F0 f))";
    return arena.parse_named(src, env);
}

inline uint32_t make_alt_b68_b0101_s1(TermArena& arena, size_t m) {
    std::unordered_map<std::string, uint32_t> empty;
    auto env = build_double_conj_env(arena);
    env["F0R"] = arena.parse_named("\\f x y. f (f x) (\\z. f y z)", empty);
    std::string chain = "BASE2";
    for (size_t i = 0; i < m; ++i) {
        std::string op = ((i & 1u) == 0u) ? "B68" : "B0101";
        chain = op + " (S (" + chain + "))";
    }
    std::string src = "(\\S. (" + chain + ") C2 C2) (C2 F0R)";
    return arena.parse_named(src, env);
}

// Track 48E / 50C / 50D / 51F Hard Witnesses for E3 A/B & E5 On-GPU `RangeTable_DAG` Audit!
inline uint32_t make_t_swap(TermArena& arena, size_t d) {
    if (d < 2) d = 2;
    std::string drv = "x";
    for (size_t i = 1; i < d; ++i) {
        drv = "(x " + drv + ")";
    }
    std::unordered_map<std::string, uint32_t> env;
    env["C2"] = arena.mk_church(2);
    std::string src = "(\\x. " + drv + ") (\\a b d. C2 (\\c. (d (b (a c))) (d c)) d)";
    return arena.parse_named(src, env);
}

inline uint32_t make_nest_l_k3_d4(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> env;
    env["C2"] = arena.mk_church(2);
    std::string src = "(\\x. (((x x) x) x)) (\\a b d. C2 (\\c. (d (b (a c))) (d c)) d)";
    return arena.parse_named(src, env);
}

inline uint32_t make_d_alt_s1(TermArena& arena, size_t m) {
    std::unordered_map<std::string, uint32_t> empty;
    uint32_t d_comb = arena.parse_named("\\x. x x", empty);
    uint32_t alts1  = make_alt_b68_b0101_s1(arena, m);
    return arena.mk_app(d_comb, alts1);
}

inline uint32_t make_ut_tower_b2sol_depth(TermArena& arena, size_t depth) {
    std::unordered_map<std::string, uint32_t> empty;
    uint32_t cur = arena.parse_named("\\a b. (\\x. (\\y. x) x) (\\c. b (a c))", empty);
    size_t lim = (depth < 1) ? 1 : depth;
    for (size_t i = 1; i < lim; ++i) {
        uint32_t b2 = arena.parse_named("\\a b. (\\x. (\\y. x) x) (\\c. b (a c))", empty);
        cur = arena.mk_app(b2, cur);
    }
    return cur;
}

inline uint32_t make_ut_tower_b2sol(TermArena& arena, size_t m) {
    size_t mv = (m < 1) ? 1 : m;
    return make_ut_tower_b2sol_depth(arena, 2 * mv + 2);
}

inline uint32_t make_ut_s284(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> empty;
    return arena.parse_named("((((\\a. a a) (\\a. a (\\b. a))) ((\\a b. b a) (\\x. x))) (\\x. x))", empty);
}

inline uint32_t make_ut_ua(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> empty;
    return arena.parse_named("\\z. ((((\\a. a a) (\\a. a (\\b. a))) ((\\a b. b a) z)) (\\x. x))", empty);
}

inline uint32_t make_ut_ub(TermArena& arena) {
    std::unordered_map<std::string, uint32_t> empty;
    return arena.parse_named("\\z. ((((\\a. a a) (\\a. a (\\b. (\\c. c c) (\\c. a)))) ((\\a b. b a) z)) (\\x. x))", empty);
}

inline uint32_t make_ki_depth(TermArena& arena, size_t k, uint32_t base) {
    uint32_t cur = base;
    for (size_t i = 0; i < k; ++i) {
        uint32_t lam_cur = arena.mk_lam(cur);
        uint32_t id = arena.mk_lam(arena.mk_var(0u));
        cur = arena.mk_app(lam_cur, id);
    }
    return cur;
}

// =============================================================================
// Sprint 56B / 57B / 56D Killer Cantor & Dual-Surviving Constructors (Group F)
// =============================================================================

inline uint32_t make_shared_nest_sq_ua(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty, env;
    uint32_t id = arena.mk_lam(arena.mk_var(0u));
    env["I"]    = id;
    env["BASE"] = make_ut_ua(arena);
    env["CORE"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. a)))", empty);
    env["ARG"]  = make_ki_depth(arena, 3, id);
    std::string body = "f" + std::to_string(k) + " ARG";
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        body = "((\\f" + ip1 + ". " + body + ") (\\z. (((f" + is + " (f" + is + " CORE)) ((\\a b. b a) z)) I)))";
    }
    return arena.parse_named("((\\f0. " + body + ") BASE)", env);
}

inline uint32_t make_shared_nest_cant_ua(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty, env;
    uint32_t id = arena.mk_lam(arena.mk_var(0u));
    env["I"]    = id;
    env["BASE"] = make_ut_ua(arena);
    env["H"]    = make_ut_ub(arena);
    env["CORE"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. a)))", empty);
    env["ARG"]  = make_ki_depth(arena, 3, id);
    std::string body = "f" + std::to_string(k) + " ARG";
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        body = "((\\f" + ip1 + ". " + body + ") (\\z. (((f" + is + " (H (f" + is + " CORE))) ((\\a b. b a) z)) I)))";
    }
    return arena.parse_named("((\\f0. " + body + ") BASE)", env);
}

inline uint32_t make_shared_2var_cant(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty, env;
    uint32_t id = arena.mk_lam(arena.mk_var(0u));
    env["I"]     = id;
    env["BASE1"] = make_ut_ua(arena);
    env["BASE2"] = make_ut_ub(arena);
    env["H1"]    = make_ut_ub(arena);
    env["H2"]    = make_ut_ua(arena);
    env["CORE1"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. a)))", empty);
    env["CORE2"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. (\\c. c c) (\\c. a))))", empty);
    env["ARG"]   = make_ki_depth(arena, 3, id);
    std::string body = "f" + std::to_string(k) + " ARG";
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        std::string f_def = "(\\z. (((f" + is + " (H1 (g" + is + " CORE1))) ((\\a b. b a) z)) I))";
        std::string g_def = "(\\z. (((g" + is + " (H2 (f" + is + " CORE2))) ((\\a b. b a) z)) I))";
        body = "((\\f" + ip1 + " g" + ip1 + ". " + body + ") " + f_def + " " + g_def + ")";
    }
    return arena.parse_named("((\\f0 g0. " + body + ") BASE1 BASE2)", env);
}

inline uint32_t db_lams(TermArena& arena, size_t count, uint32_t body) {
    for (size_t i = 0; i < count; ++i) body = arena.mk_lam(body);
    return body;
}

inline uint32_t db_lift_rec(TermArena& arena, uint32_t tid, uint32_t d, uint32_t cutoff) {
    TermNode nd = arena.nodes[tid];
    if (nd.kind == TermKind::Var) {
        return (nd.a >= cutoff) ? arena.mk_var(nd.a + d) : tid;
    }
    if (nd.kind == TermKind::Lam) {
        uint32_t nb = db_lift_rec(arena, nd.a, d, cutoff + 1u);
        return arena.mk_lam(nb);
    }
    uint32_t nf = db_lift_rec(arena, nd.a, d, cutoff);
    uint32_t na = db_lift_rec(arena, nd.b, d, cutoff);
    return arena.mk_app(nf, na);
}

inline uint32_t db_lift(TermArena& arena, uint32_t tid, uint32_t d) {
    return (d == 0u) ? tid : db_lift_rec(arena, tid, d, 0u);
}

inline uint32_t db_id(TermArena& arena) { return arena.mk_lam(arena.mk_var(0u)); }
inline uint32_t db_d(TermArena& arena)  { uint32_t v0 = arena.mk_var(0u); return arena.mk_lam(arena.mk_app(v0, v0)); }
inline uint32_t db_k(TermArena& arena)  { return arena.mk_lam(arena.mk_lam(arena.mk_var(1u))); }
inline uint32_t db_kdup(TermArena& arena) {
    // \x. (\y. x) x
    uint32_t inner = arena.mk_lam(arena.mk_var(1u));
    return arena.mk_lam(arena.mk_app(inner, arena.mk_var(0u)));
}

inline uint32_t db_fc(TermArena& arena) {
    uint32_t id = db_id(arena);
    uint32_t left = arena.mk_lam(arena.mk_app(arena.mk_var(0u), id));
    uint32_t right = arena.mk_lam(arena.mk_var(1u));
    return arena.mk_lam(arena.mk_app(left, right));
}

inline uint32_t db_ut_exp_lam(TermArena& arena) {
    uint32_t k = db_k(arena);
    uint32_t v0 = arena.mk_var(0u);
    uint32_t id = db_id(arena);
    return arena.mk_lam(arena.mk_app(arena.mk_app(k, v0), id));
}

inline uint32_t db_l_pow(TermArena& arena, size_t k, uint32_t u) {
    for (size_t i = 0; i < k; ++i) {
        uint32_t lu = db_lift(arena, u, 1u);
        u = arena.mk_lam(arena.mk_app(lu, arena.mk_var(0u)));
    }
    return u;
}

inline uint32_t db_k_ret(TermArena& arena, size_t s, uint32_t e) {
    for (size_t i = 0; i < s; ++i) {
        uint32_t le = db_lift(arena, e, 1u);
        e = arena.mk_app(arena.mk_lam(le), db_id(arena));
    }
    return e;
}

inline uint32_t db_s_comb(TermArena& arena) {
    uint32_t v0 = arena.mk_var(0u);
    return arena.mk_lam(arena.mk_app(v0, db_id(arena)));
}

inline uint32_t db_w_wrap(TermArena& arena, uint32_t t) {
    return arena.mk_app(arena.mk_lam(db_lift(arena, t, 1u)), db_id(arena));
}

inline uint32_t db_c_comp(TermArena& arena, uint32_t f, uint32_t g) {
    uint32_t lf = db_lift(arena, f, 1u);
    uint32_t lg = db_lift(arena, g, 1u);
    uint32_t v0 = arena.mk_var(0u);
    return arena.mk_lam(arena.mk_app(lg, arena.mk_app(lf, v0)));
}

inline uint32_t db_u_pr6(TermArena& arena, uint32_t f) {
    uint32_t ws = db_w_wrap(arena, db_s_comb(arena));
    uint32_t lf = db_lift(arena, f, 1u);
    uint32_t fk = arena.mk_app(lf, db_k(arena));
    uint32_t fkx = arena.mk_app(fk, arena.mk_var(0u));
    return arena.mk_lam(arena.mk_app(ws, fkx));
}

inline uint32_t db_e_pr6(TermArena& arena) {
    uint32_t cc = db_c_comp(arena, db_fc(arena), db_fc(arena));
    return db_u_pr6(arena, cc);
}

inline uint32_t db_n0_pr6(TermArena& arena) {
    uint32_t u3 = db_u_pr6(arena, db_l_pow(arena, 3, db_fc(arena)));
    return db_c_comp(arena, u3, db_e_pr6(arena));
}

inline uint32_t db_n1_pr6(TermArena& arena) {
    uint32_t u4 = db_u_pr6(arena, db_l_pow(arena, 4, db_fc(arena)));
    return db_c_comp(arena, u4, db_e_pr6(arena));
}

inline uint32_t make_ut_g_hybrid(TermArena& arena) {
    return db_c_comp(arena, db_ut_exp_lam(arena), db_e_pr6(arena));
}

inline uint32_t make_ut_g_mini(TermArena& arena) {
    uint32_t head = arena.mk_lam(arena.mk_lam(arena.mk_app(arena.mk_var(1u), db_id(arena))));
    uint32_t fck = arena.mk_app(db_fc(arena), db_k(arena));
    uint32_t fcfck = arena.mk_app(db_fc(arena), fck);
    uint32_t arg = arena.mk_app(fcfck, arena.mk_var(0u));
    return arena.mk_lam(arena.mk_app(arena.mk_app(head, arg), db_id(arena)));
}

inline std::tuple<uint32_t, size_t, size_t> make_t_dual_tqbf_var(
    TermArena& arena, const std::string& prefix, size_t var_idx
) {
    struct Op { bool is_gen; int32_t a; int32_t b; };
    struct Prog {
        std::vector<Op> ops = {{true, 0, 0}, {true, 0, 0}, {true, 0, 0}};
        std::map<std::pair<int32_t, int32_t>, int32_t> memo;
        int32_t mul2(int32_t a, int32_t b) {
            auto it = memo.find({a, b});
            if (it != memo.end()) return it->second;
            int32_t id = static_cast<int32_t>(ops.size());
            ops.push_back(Op{false, a, b});
            memo[{a, b}] = id;
            return id;
        }
        int32_t mul(std::initializer_list<int32_t> items) {
            auto it = items.begin();
            int32_t acc = *it++;
            for (; it != items.end(); ++it) acc = mul2(acc, *it);
            return acc;
        }
        int32_t conj(int32_t a, int32_t b) { return mul({-b, a, b}); }
    };

    size_t n = prefix.size();
    Prog p;
    int32_t c = 1, c1 = 2;
    int32_t c2 = p.conj(c1, c);
    int32_t c3 = p.conj(c2, c);
    int32_t b = p.mul({c1, c1, -c2, -c1});
    int32_t d = p.mul({c1, c2, c2, -c3, -c2, -c1});
    int32_t e = p.conj(d, b);
    int32_t ce_b = p.conj(e, b);
    int32_t g_reg = p.mul({ce_b, -e});

    std::vector<int32_t> powers = {c};
    for (size_t i = 0; i < n; ++i) {
        int32_t last = powers.back();
        powers.push_back(p.mul2(last, last));
    }
    auto repeat = [&](int32_t u, size_t start, size_t end) -> int32_t {
        for (size_t k = start; k < end; ++k) {
            int32_t cu = p.conj(u, powers[k]);
            u = p.mul2(u, cu);
        }
        return u;
    };
    int32_t big_b = repeat(b, 0, n);
    int32_t big_d = repeat(d, 0, n);
    int32_t big_t = repeat(g_reg, 0, n);
    std::vector<int32_t> vars;
    for (size_t i = 0; i < n; ++i) {
        int32_t r0 = repeat(g_reg, 0, i);
        int32_t cj = p.conj(r0, powers[i]);
        vars.push_back(repeat(cj, i + 1, n));
    }
    auto negate = [&](int32_t u) -> int32_t { return p.mul2(-u, big_t); };
    auto conjunction = [&](int32_t u, int32_t v) -> int32_t {
        int32_t a = p.conj(u, big_d);
        int32_t mbd = p.mul2(-big_b, big_d);
        int32_t z = p.conj(v, mbd);
        return p.mul({-a, -z, a, z});
    };
    auto disjunction = [&](int32_t u, int32_t v) -> int32_t {
        return negate(conjunction(negate(u), negate(v)));
    };

    int32_t u = vars[var_idx];
    for (size_t i = 0; i < n; ++i) {
        char qb = prefix[n - 1 - i];
        int32_t shifted = p.conj(u, -powers[i]);
        u = (qb == 'A') ? conjunction(u, shifted) : disjunction(u, shifted);
    }
    int32_t h = p.mul({c1, c2, c3, -c1, -c1, -c});
    int32_t out = negate(u);
    out = p.mul({out, out, -g_reg});
    int32_t output = p.conj(out, h);

    auto ins = [&](int32_t i) -> std::tuple<bool, int32_t, int32_t> {
        const Op& op = p.ops[static_cast<size_t>(i < 0 ? -i : i)];
        if (op.is_gen) return {true, i, 0};
        if (i > 0) return {false, op.a, op.b};
        return {false, -op.b, -op.a};
    };

    std::vector<int32_t> live_sorted;
    {
        std::map<std::pair<uint32_t, int32_t>, bool> live;
        auto add_live = [&](int32_t x) {
            live[{static_cast<uint32_t>(x < 0 ? -x : x), x}] = true;
        };
        add_live(output);
        for (int32_t i = static_cast<int32_t>(p.ops.size()) - 1; i >= 3; --i) {
            int32_t ks[2] = {i, -i};
            for (int32_t k : ks) {
                if (live.count({static_cast<uint32_t>(i), k})) {
                    bool is_g; int32_t a, bv;
                    std::tie(is_g, a, bv) = ins(k);
                    if (!is_g) { add_live(a); add_live(bv); }
                }
            }
        }
        for (const auto& kv : live) live_sorted.push_back(kv.first.second);
    }

    struct Gate { uint8_t kind; int32_t g; size_t a; size_t b; }; // 0=Gen, 1=Pass, 2=Mul
    std::vector<Gate> gates;
    std::vector<size_t> gdepth;
    std::map<int32_t, size_t> reg;
    std::map<size_t, size_t> pad;
    auto extend = [&](size_t idx, size_t target_d) -> size_t {
        while (gdepth[idx] < target_d) {
            auto it = pad.find(idx);
            if (it != pad.end()) {
                idx = it->second;
            } else {
                size_t nid = gates.size();
                size_t nd = gdepth[idx] + 1;
                gates.push_back(Gate{1u, 0, idx, 0});
                gdepth.push_back(nd);
                pad[idx] = nid;
                idx = nid;
            }
        }
        return idx;
    };
    for (int32_t i : live_sorted) {
        bool is_g; int32_t a, bv;
        std::tie(is_g, a, bv) = ins(i);
        if (is_g) {
            size_t nid = gates.size();
            gates.push_back(Gate{0u, a, 0, 0});
            gdepth.push_back(0);
            reg[i] = nid;
        } else {
            size_t ra = reg[a], rb = reg[bv];
            size_t dm = (gdepth[ra] >= gdepth[rb]) ? gdepth[ra] : gdepth[rb];
            size_t ea = extend(ra, dm);
            size_t eb = extend(rb, dm);
            size_t nid = gates.size();
            gates.push_back(Gate{2u, 0, ea, eb});
            gdepth.push_back(dm + 1);
            reg[i] = nid;
        }
    }
    size_t depth = gdepth.back();
    size_t gate_count = gates.size();

    size_t r = depth + 7;
    size_t s = depth + 8;
    uint32_t outer_lam = arena.mk_lam(db_lams(arena, r, arena.mk_app(arena.mk_var(static_cast<uint32_t>(r)), db_id(arena))));
    uint32_t kr = db_k_ret(arena, s, db_id(arena));
    uint32_t body = arena.mk_app(outer_lam, arena.mk_app(arena.mk_var(0u), kr));

    for (size_t ii = gates.size(); ii > 0; --ii) {
        size_t i = ii - 1;
        uint32_t t = 0u;
        if (gates[i].kind == 0u) {
            int32_t gs = gates[i].g;
            if (gs == 1)      t = db_l_pow(arena, 6, db_fc(arena));
            else if (gs == 2) t = db_l_pow(arena, 7, db_fc(arena));
            else if (gs == -1) t = db_c_comp(arena, db_n0_pr6(arena), db_l_pow(arena, 5, db_ut_exp_lam(arena)));
            else if (gs == -2) t = db_c_comp(arena, db_n1_pr6(arena), db_l_pow(arena, 6, db_ut_exp_lam(arena)));
        } else if (gates[i].kind == 1u) {
            uint32_t v = arena.mk_var(static_cast<uint32_t>(i - gates[i].a));
            t = arena.mk_lam(arena.mk_app(v, arena.mk_var(0u)));
        } else {
            uint32_t cur = arena.mk_var(0u);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].a)), cur);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].b)), cur);
            t = arena.mk_lam(cur);
        }
        body = arena.mk_app(arena.mk_lam(body), t);
    }
    return {body, depth, gate_count};
}

// =============================================================================
// Sprint 58B / 58D Adversarial Crucible Term Builders (Exact Parity to benchmarks.rs v0.8.7!)
// =============================================================================

inline uint32_t make_cant_fn_ua(TermArena& arena, size_t k) {
    std::unordered_map<std::string, uint32_t> empty, env;
    env["I"]    = db_id(arena);
    env["BASE"] = make_ut_ua(arena);
    env["H"]    = make_ut_ub(arena);
    env["CORE"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. a)))", empty);
    std::string body = "f" + std::to_string(k);
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        body = "((\\f" + ip1 + ". " + body + ") (\\z. (((f" + is + " (H (f" + is + " CORE))) ((\\a b. b a) z)) I)))";
    }
    return arena.parse_named("((\\f0. " + body + ") BASE)", env);
}

inline uint32_t make_sq_c2_on_cant(TermArena& arena, size_t k, size_t s) {
    std::unordered_map<std::string, uint32_t> env;
    env["WK"]  = make_cant_fn_ua(arena, k);
    env["ARG"] = make_ki_depth(arena, 3, db_id(arena));
    std::string body = "g" + std::to_string(s) + " ARG";
    for (size_t jj = s; jj > 0; --jj) {
        size_t j = jj - 1;
        std::string js = std::to_string(j), jp1 = std::to_string(j + 1);
        body = "((\\g" + jp1 + ". " + body + ") (C2 g" + js + "))";
    }
    return arena.parse_named("((\\C2. ((\\g0. " + body + ") WK)) (\\f x. f (f x)))", env);
}

inline uint32_t make_cant_then_sq_box(TermArena& arena, size_t k, size_t s) {
    std::unordered_map<std::string, uint32_t> empty, env;
    uint32_t id = db_id(arena);
    env["I"]    = id;
    env["BASE"] = make_ut_ua(arena);
    env["H"]    = make_ut_ub(arena);
    env["CORE"] = arena.parse_named("((\\a. a a) (\\a. a (\\b. a)))", empty);
    env["ARG"]  = make_ki_depth(arena, 3, id);
    std::string body = "g" + std::to_string(s) + " ARG";
    for (size_t jj = s; jj > 0; --jj) {
        size_t j = jj - 1;
        std::string js = std::to_string(j), jp1 = std::to_string(j + 1);
        body = "((\\g" + jp1 + ". " + body + ") (\\z. (((g" + js + " (g" + js + " CORE)) ((\\a b. b a) z)) I)))";
    }
    body = "((\\g0. " + body + ") f" + std::to_string(k) + ")";
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        body = "((\\f" + ip1 + ". " + body + ") (\\z. (((f" + is + " (H (f" + is + " CORE))) ((\\a b. b a) z)) I)))";
    }
    return arena.parse_named("((\\f0. " + body + ") BASE)", env);
}

inline uint32_t make_ho_cant_sq(TermArena& arena, size_t k, size_t s) {
    auto env = build_double_conj_env(arena);
    std::string body = "g" + std::to_string(s) + " BBASE2 C3 C2";
    for (size_t jj = s; jj > 0; --jj) {
        size_t j = jj - 1;
        std::string js = std::to_string(j), jp1 = std::to_string(j + 1);
        body = "(\\g" + jp1 + ". " + body + ") (\\x. g" + js + " (g" + js + " x))";
    }
    body = "(\\g0. " + body + ") f" + std::to_string(k);
    for (size_t ii = k; ii > 0; --ii) {
        size_t i = ii - 1;
        std::string is = std::to_string(i), ip1 = std::to_string(i + 1);
        body = "(\\f" + ip1 + ". " + body + ") (\\x. f" + is + " (HB (f" + is + " x)))";
    }
    std::string src = "(\\FA HB. (\\f0. " + body + ") FA) (\\f. B68 (F0 (B0101 (F1 f)))) (\\f. B68_01 (F2 (B01 (F3 f))))";
    return arena.parse_named(src, env);
}

inline uint32_t db_bf_exact_slp_z0(TermArena& arena, size_t j) {
    struct Op { bool is_gen; int32_t a; int32_t b; };
    struct Prog {
        std::vector<Op> ops = {{true, 0, 0}, {true, 0, 0}, {true, 0, 0}};
        std::map<std::pair<int32_t, int32_t>, int32_t> memo;
        int32_t mul2(int32_t a, int32_t b) {
            auto it = memo.find({a, b});
            if (it != memo.end()) return it->second;
            int32_t id = static_cast<int32_t>(ops.size());
            ops.push_back(Op{false, a, b});
            memo[{a, b}] = id;
            return id;
        }
        int32_t mul(std::initializer_list<int32_t> items) {
            auto it = items.begin();
            int32_t acc = *it++;
            for (; it != items.end(); ++it) acc = mul2(acc, *it);
            return acc;
        }
    };
    Prog p;
    int32_t g = p.mul2(1, -2);
    int32_t c_alt = p.mul2(-2, 1);
    int32_t h = g;
    for (size_t i = 0; i < j; ++i) h = p.mul2(h, h);
    int32_t u0 = p.mul({h, c_alt, -h, -c_alt});
    int32_t u = u0;
    for (size_t i = 0; i < j; ++i) u = p.mul2(u, u);

    auto ins = [&](int32_t i) -> std::tuple<bool, int32_t, int32_t> {
        const Op& op = p.ops[static_cast<size_t>(i < 0 ? -i : i)];
        if (op.is_gen) return {true, i, 0};
        if (i > 0) return {false, op.a, op.b};
        return {false, -op.b, -op.a};
    };
    std::vector<int32_t> live_sorted;
    {
        std::map<std::pair<uint32_t, int32_t>, bool> live;
        auto add_live = [&](int32_t x) { live[{static_cast<uint32_t>(x < 0 ? -x : x), x}] = true; };
        add_live(u);
        for (int32_t i = static_cast<int32_t>(p.ops.size()) - 1; i >= 3; --i) {
            int32_t ks[2] = {i, -i};
            for (int32_t k : ks) {
                if (live.count({static_cast<uint32_t>(i), k})) {
                    bool is_g; int32_t a, bv;
                    std::tie(is_g, a, bv) = ins(k);
                    if (!is_g) { add_live(a); add_live(bv); }
                }
            }
        }
        for (const auto& kv : live) live_sorted.push_back(kv.first.second);
    }
    struct Gate { uint8_t kind; int32_t g; size_t a; size_t b; };
    std::vector<Gate> gates;
    std::vector<size_t> gdepth;
    std::map<int32_t, size_t> reg;
    std::map<size_t, size_t> pad;
    auto extend = [&](size_t idx, size_t target_d) -> size_t {
        while (gdepth[idx] < target_d) {
            auto it = pad.find(idx);
            if (it != pad.end()) {
                idx = it->second;
            } else {
                size_t nid = gates.size();
                size_t nd = gdepth[idx] + 1;
                gates.push_back(Gate{1u, 0, idx, 0});
                gdepth.push_back(nd);
                pad[idx] = nid;
                idx = nid;
            }
        }
        return idx;
    };
    for (int32_t i : live_sorted) {
        bool is_g; int32_t a, bv;
        std::tie(is_g, a, bv) = ins(i);
        if (is_g) {
            size_t nid = gates.size();
            gates.push_back(Gate{0u, a, 0, 0});
            gdepth.push_back(0);
            reg[i] = nid;
        } else {
            size_t ra = reg[a], rb = reg[bv];
            size_t dm = (gdepth[ra] >= gdepth[rb]) ? gdepth[ra] : gdepth[rb];
            size_t ea = extend(ra, dm);
            size_t eb = extend(rb, dm);
            size_t nid = gates.size();
            gates.push_back(Gate{2u, 0, ea, eb});
            gdepth.push_back(dm + 1);
            reg[i] = nid;
        }
    }
    uint32_t body = arena.mk_var(0u);
    for (size_t ii = gates.size(); ii > 0; --ii) {
        size_t i = ii - 1;
        uint32_t t = 0u;
        if (gates[i].kind == 0u) {
            int32_t gs = gates[i].g;
            size_t idx = static_cast<size_t>(gs < 0 ? -gs : gs) - 1;
            uint32_t base = (gs > 0) ? db_fc(arena) : db_ut_exp_lam(arena);
            t = db_l_pow(arena, idx, base);
        } else if (gates[i].kind == 1u) {
            uint32_t v = arena.mk_var(static_cast<uint32_t>(i - gates[i].a));
            t = arena.mk_lam(arena.mk_app(v, arena.mk_var(0u)));
        } else {
            uint32_t cur = arena.mk_var(0u);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].a)), cur);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].b)), cur);
            t = arena.mk_lam(cur);
        }
        body = arena.mk_app(arena.mk_lam(body), t);
    }
    return body;
}

inline uint32_t make_veri_sq(TermArena& arena, size_t j, size_t m, size_t s) {
    struct LetGate { uint8_t kind; uint32_t tid; size_t a; size_t b; }; // 0=Val, 1=Id, 2=Mul
    uint32_t slp_j = db_bf_exact_slp_z0(arena, j);
    std::vector<LetGate> gates = {LetGate{0u, slp_j, 0, 0}};
    while (gates.size() < m) gates.push_back(LetGate{1u, 0u, 0, 0});
    std::vector<size_t> h_idxs;
    for (size_t r = 1; r <= m; ++r) {
        uint32_t dist = static_cast<uint32_t>(gates.size());
        uint32_t v_dr1 = arena.mk_var(dist + static_cast<uint32_t>(r));
        uint32_t v_dr2 = arena.mk_var(dist + static_cast<uint32_t>(r));
        uint32_t vr    = arena.mk_var(static_cast<uint32_t>(r));
        uint32_t inner = arena.mk_app(v_dr1, arena.mk_app(v_dr2, vr));
        uint32_t t_h = db_lams(arena, r, inner);
        for (size_t q = 0; q < r; ++q) t_h = arena.mk_app(t_h, db_id(arena));
        h_idxs.push_back(gates.size());
        gates.push_back(LetGate{0u, arena.mk_lam(t_h), 0, 0});
    }
    size_t cur = h_idxs[0];
    for (size_t idx = 1; idx < h_idxs.size(); ++idx) {
        size_t nxt = gates.size();
        gates.push_back(LetGate{2u, 0u, h_idxs[idx], cur});
        cur = nxt;
    }
    for (size_t q = 0; q < s; ++q) {
        size_t nxt = gates.size();
        gates.push_back(LetGate{2u, 0u, cur, cur});
        cur = nxt;
    }
    uint32_t body = arena.mk_var(0u);
    for (size_t ii = gates.size(); ii > 0; --ii) {
        size_t i = ii - 1;
        uint32_t t = 0u;
        if (gates[i].kind == 0u)      t = gates[i].tid;
        else if (gates[i].kind == 1u) t = db_id(arena);
        else {
            uint32_t cur_t = arena.mk_var(0u);
            cur_t = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].a)), cur_t);
            cur_t = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].b)), cur_t);
            t = arena.mk_lam(cur_t);
        }
        body = arena.mk_app(arena.mk_lam(body), t);
    }
    return body;
}

inline uint32_t db_chain(TermArena& arena, const std::vector<uint32_t>& fs) {
    uint32_t body = arena.mk_var(0u);
    for (uint32_t f : fs) {
        body = arena.mk_app(db_lift(arena, f, 1u), body);
    }
    return arena.mk_lam(body);
}

inline uint32_t db_ut_s284_lam(TermArena& arena) {
    uint32_t ut_s50 = arena.mk_lam(arena.mk_app(arena.mk_var(0u), arena.mk_lam(arena.mk_var(1u))));
    uint32_t ut_swap1 = db_lams(arena, 2, arena.mk_app(arena.mk_var(0u), arena.mk_var(1u)));
    uint32_t a1 = arena.mk_app(db_d(arena), ut_s50);
    uint32_t a2 = arena.mk_app(ut_swap1, db_id(arena));
    uint32_t ut_s284 = arena.mk_app(arena.mk_app(a1, a2), db_id(arena));
    return arena.mk_lam(arena.mk_app(ut_s284, arena.mk_var(0u)));
}

inline uint32_t make_ut_eq_exp_h2(TermArena& arena, size_t k) {
    uint32_t fk = db_k(arena);
    for (size_t i = 0; i < k; ++i) fk = arena.mk_app(db_fc(arena), fk);
    uint32_t kret_s = db_k_ret(arena, 1, db_s_comb(arena));
    uint32_t g_inline = arena.mk_app(db_lift(arena, kret_s, 1u), arena.mk_app(db_lift(arena, fk, 1u), arena.mk_var(0u)));
    uint32_t kret_fc = db_k_ret(arena, 1, db_fc(arena));
    uint32_t body = arena.mk_app(db_lift(arena, kret_fc, 1u), g_inline);
    for (size_t j = k; j >= 2; --j) {
        uint32_t lj = db_l_pow(arena, j, db_ut_exp_lam(arena));
        body = arena.mk_app(db_lift(arena, lj, 1u), body);
    }
    return arena.mk_lam(body);
}

inline uint32_t make_ut_eq_exp_h2_comm3(TermArena& arena) {
    return db_c_comp(arena, db_ut_s284_lam(arena), make_ut_eq_exp_h2(arena, 3));
}

inline std::tuple<uint32_t, size_t, size_t> make_t_eq_tqbf_var(
    TermArena& arena, const std::string& prefix, size_t var_idx
) {
    struct Op { bool is_gen; int32_t a; int32_t b; };
    struct Prog {
        std::vector<Op> ops = {{true, 0, 0}, {true, 0, 0}, {true, 0, 0}};
        std::map<std::pair<int32_t, int32_t>, int32_t> memo;
        int32_t mul2(int32_t a, int32_t b) {
            auto it = memo.find({a, b});
            if (it != memo.end()) return it->second;
            int32_t id = static_cast<int32_t>(ops.size());
            ops.push_back(Op{false, a, b});
            memo[{a, b}] = id;
            return id;
        }
        int32_t mul(std::initializer_list<int32_t> items) {
            auto it = items.begin();
            int32_t acc = *it++;
            for (; it != items.end(); ++it) acc = mul2(acc, *it);
            return acc;
        }
        int32_t conj(int32_t a, int32_t b) { return mul({-b, a, b}); }
    };
    size_t n = prefix.size();
    Prog p;
    int32_t c = 1, c1 = 2;
    int32_t c2 = p.conj(c1, c);
    int32_t c3 = p.conj(c2, c);
    int32_t b = p.mul({c1, c1, -c2, -c1});
    int32_t d = p.mul({c1, c2, c2, -c3, -c2, -c1});
    int32_t e = p.conj(d, b);
    int32_t ce_b = p.conj(e, b);
    int32_t g_reg = p.mul({ce_b, -e});

    std::vector<int32_t> powers = {c};
    for (size_t i = 0; i < n; ++i) {
        int32_t last = powers.back();
        powers.push_back(p.mul2(last, last));
    }
    auto repeat = [&](int32_t u, size_t start, size_t end) -> int32_t {
        for (size_t k = start; k < end; ++k) {
            int32_t cu = p.conj(u, powers[k]);
            u = p.mul2(u, cu);
        }
        return u;
    };
    int32_t big_b = repeat(b, 0, n);
    int32_t big_d = repeat(d, 0, n);
    int32_t big_t = repeat(g_reg, 0, n);
    std::vector<int32_t> vars;
    for (size_t i = 0; i < n; ++i) {
        int32_t r0 = repeat(g_reg, 0, i);
        int32_t cj = p.conj(r0, powers[i]);
        vars.push_back(repeat(cj, i + 1, n));
    }
    auto negate = [&](int32_t u) -> int32_t { return p.mul2(-u, big_t); };
    auto conjunction = [&](int32_t u, int32_t v) -> int32_t {
        int32_t a = p.conj(u, big_d);
        int32_t mbd = p.mul2(-big_b, big_d);
        int32_t z = p.conj(v, mbd);
        return p.mul({-a, -z, a, z});
    };
    auto disjunction = [&](int32_t u, int32_t v) -> int32_t {
        return negate(conjunction(negate(u), negate(v)));
    };
    int32_t u = vars[var_idx];
    for (size_t i = 0; i < n; ++i) {
        char qb = prefix[n - 1 - i];
        int32_t shifted = p.conj(u, -powers[i]);
        u = (qb == 'A') ? conjunction(u, shifted) : disjunction(u, shifted);
    }
    int32_t h = p.mul({c1, c2, c3, -c1, -c1, -c});
    int32_t out = negate(u);
    out = p.mul({out, out, -g_reg});
    int32_t output = p.conj(out, h);

    auto ins = [&](int32_t i) -> std::tuple<bool, int32_t, int32_t> {
        const Op& op = p.ops[static_cast<size_t>(i < 0 ? -i : i)];
        if (op.is_gen) return {true, i, 0};
        if (i > 0) return {false, op.a, op.b};
        return {false, -op.b, -op.a};
    };
    std::vector<int32_t> live_sorted;
    {
        std::map<std::pair<uint32_t, int32_t>, bool> live;
        auto add_live = [&](int32_t x) { live[{static_cast<uint32_t>(x < 0 ? -x : x), x}] = true; };
        add_live(output);
        for (int32_t i = static_cast<int32_t>(p.ops.size()) - 1; i >= 3; --i) {
            int32_t ks[2] = {i, -i};
            for (int32_t k : ks) {
                if (live.count({static_cast<uint32_t>(i), k})) {
                    bool is_g; int32_t a, bv;
                    std::tie(is_g, a, bv) = ins(k);
                    if (!is_g) { add_live(a); add_live(bv); }
                }
            }
        }
        for (const auto& kv : live) live_sorted.push_back(kv.first.second);
    }
    struct Gate { uint8_t kind; int32_t g; size_t a; size_t b; };
    std::vector<Gate> gates;
    std::vector<size_t> gdepth;
    std::map<int32_t, size_t> reg;
    std::map<size_t, size_t> pad;
    auto extend = [&](size_t idx, size_t target_d) -> size_t {
        while (gdepth[idx] < target_d) {
            auto it = pad.find(idx);
            if (it != pad.end()) {
                idx = it->second;
            } else {
                size_t nid = gates.size();
                size_t nd = gdepth[idx] + 1;
                gates.push_back(Gate{1u, 0, idx, 0});
                gdepth.push_back(nd);
                pad[idx] = nid;
                idx = nid;
            }
        }
        return idx;
    };
    for (int32_t i : live_sorted) {
        bool is_g; int32_t a, bv;
        std::tie(is_g, a, bv) = ins(i);
        if (is_g) {
            size_t nid = gates.size();
            gates.push_back(Gate{0u, a, 0, 0});
            gdepth.push_back(0);
            reg[i] = nid;
        } else {
            size_t ra = reg[a], rb = reg[bv];
            size_t dm = (gdepth[ra] >= gdepth[rb]) ? gdepth[ra] : gdepth[rb];
            size_t ea = extend(ra, dm);
            size_t eb = extend(rb, dm);
            size_t nid = gates.size();
            gates.push_back(Gate{2u, 0, ea, eb});
            gdepth.push_back(dm + 1);
            reg[i] = nid;
        }
    }
    size_t depth = gdepth.back();
    size_t gate_count = gates.size();

    size_t r = depth + 7;
    size_t s = depth + 8;
    uint32_t outer_lam = arena.mk_lam(db_lams(arena, r, arena.mk_app(arena.mk_var(static_cast<uint32_t>(r)), db_id(arena))));
    uint32_t kr = db_k_ret(arena, s, db_id(arena));
    uint32_t body = arena.mk_app(outer_lam, arena.mk_app(arena.mk_var(0u), kr));

    for (size_t ii = gates.size(); ii > 0; --ii) {
        size_t i = ii - 1;
        uint32_t t = 0u;
        if (gates[i].kind == 0u) {
            int32_t gs = gates[i].g;
            if (gs == 1)      t = db_l_pow(arena, 6, db_fc(arena));
            else if (gs == 2) t = db_l_pow(arena, 7, db_fc(arena));
            else if (gs == -1) {
                uint32_t h1 = make_ut_eq_exp_h2(arena, 3);
                uint32_t l1h = db_l_pow(arena, 1, make_ut_eq_exp_h2(arena, 3));
                uint32_t l4fc = db_l_pow(arena, 4, db_fc(arena));
                t = db_chain(arena, {h1, l1h, l4fc});
            } else if (gs == -2) {
                uint32_t h1 = make_ut_eq_exp_h2(arena, 3);
                uint32_t l2h = db_l_pow(arena, 2, make_ut_eq_exp_h2(arena, 3));
                uint32_t l5fc = db_l_pow(arena, 5, db_fc(arena));
                t = db_chain(arena, {h1, l2h, l5fc});
            }
        } else if (gates[i].kind == 1u) {
            uint32_t v = arena.mk_var(static_cast<uint32_t>(i - gates[i].a));
            t = arena.mk_lam(arena.mk_app(v, arena.mk_var(0u)));
        } else {
            uint32_t cur = arena.mk_var(0u);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].a)), cur);
            cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(i - gates[i].b)), cur);
            t = arena.mk_lam(cur);
        }
        body = arena.mk_app(arena.mk_lam(body), t);
    }
    return {body, depth, gate_count};
}

inline uint32_t make_ut_m1(TermArena& arena) {
    uint32_t l_inner = arena.mk_lam(arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)));
    uint32_t l_mid   = arena.mk_lam(arena.mk_app(arena.mk_var(1u), l_inner));
    uint32_t l_out   = arena.mk_lam(arena.mk_app(arena.mk_var(0u), l_mid));
    return arena.mk_app(db_d(arena), l_out);
}

inline uint32_t make_read_pn(TermArena& arena, bool val) {
    uint32_t b = val ? db_k(arena) : db_lams(arena, 2, arena.mk_var(0u));
    uint32_t br_t = arena.mk_lam(arena.mk_app(arena.mk_var(0u), db_d(arena)));
    uint32_t br_f = arena.mk_lam(arena.mk_app(arena.mk_var(0u), db_id(arena)));
    return arena.mk_app(arena.mk_app(arena.mk_app(b, br_t), br_f), db_kdup(arena));
}

// =============================================================================
// Sprint 61B / 61D / 60E / 61E GPU Singularity Suite Constructors (Group H)
// =============================================================================

// Exact Sprint 61B `ExpRocket(k)`: `|t| = 15k + 167`, `Theta(2^k)` transient pieces before PL-IVT germ!
inline uint32_t make_exp_b_rocket(TermArena& arena, size_t k) {
    struct LetDef {
        std::string name;
        std::function<uint32_t(const std::unordered_map<std::string, uint32_t>&)> rhs;
    };
    uint32_t c2_t     = arena.mk_church(2);
    uint32_t l_op_t   = db_lams(arena, 2, arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)));
    uint32_t bump_fc  = db_u_pr6(arena, db_fc(arena));
    uint32_t l2_h2_3  = db_l_pow(arena, 2, make_ut_eq_exp_h2(arena, 3));
    uint32_t fc_t     = db_fc(arena);

    std::vector<LetDef> defs;
    defs.push_back({"C2", [&](const std::unordered_map<std::string, uint32_t>& e) {
        return db_lift(arena, c2_t, static_cast<uint32_t>(e.size()));
    }});
    defs.push_back({"S0", [&](const std::unordered_map<std::string, uint32_t>& e) {
        return db_lift(arena, l_op_t, static_cast<uint32_t>(e.size()));
    }});
    for (size_t i = 1; i <= k + 1; ++i) {
        std::string prev = "S" + std::to_string(i - 1);
        defs.push_back({"S" + std::to_string(i), [&, prev](const std::unordered_map<std::string, uint32_t>& e) {
            return arena.mk_app(arena.mk_var(e.at("C2")), arena.mk_var(e.at(prev)));
        }});
    }
    defs.push_back({"B0", [&](const std::unordered_map<std::string, uint32_t>& e) {
        return db_lift(arena, bump_fc, static_cast<uint32_t>(e.size()));
    }});
    for (size_t i = 1; i <= k; ++i) {
        std::string bp = "B" + std::to_string(i - 1);
        std::string sp = "S" + std::to_string(i);
        defs.push_back({"B" + std::to_string(i), [&, bp, sp](const std::unordered_map<std::string, uint32_t>& e) {
            uint32_t bi = e.at(bp) + 1u;
            uint32_t si = e.at(sp) + 1u;
            uint32_t s_b = arena.mk_app(arena.mk_var(si), arena.mk_var(bi));
            uint32_t s_b_0 = arena.mk_app(s_b, arena.mk_var(0u));
            return arena.mk_lam(arena.mk_app(arena.mk_var(bi), s_b_0));
        }});
    }

    std::function<uint32_t(size_t, const std::unordered_map<std::string, uint32_t>&)> go =
        [&](size_t idx, const std::unordered_map<std::string, uint32_t>& env) -> uint32_t {
            if (idx == defs.size()) {
                uint32_t d = static_cast<uint32_t>(env.size()) + 1u;
                uint32_t bk = env.at("B" + std::to_string(k)) + 1u;
                uint32_t sk1 = env.at("S" + std::to_string(k + 1)) + 1u;
                uint32_t germ_l = db_lift(arena, l2_h2_3, d);
                uint32_t fc_l = db_lift(arena, fc_t, d);
                uint32_t inner = arena.mk_app(arena.mk_app(arena.mk_var(sk1), germ_l), arena.mk_var(0u));
                return arena.mk_lam(arena.mk_app(fc_l, arena.mk_app(arena.mk_var(bk), inner)));
            }
            uint32_t rhs = defs[idx].rhs(env);
            std::unordered_map<std::string, uint32_t> nenv;
            for (const auto& kv : env) nenv[kv.first] = kv.second + 1u;
            nenv[defs[idx].name] = 0u;
            return arena.mk_app(arena.mk_lam(go(idx + 1, nenv)), rhs);
        };
    return go(0, {});
}

// Live `OpNet` driver `C_2^s(ExpRocket(k)) I` (Sprint 61B Section 3C)
inline uint32_t make_c2_s_exp_rocket_i(TermArena& arena, size_t k, size_t s) {
    uint32_t rk = make_exp_b_rocket(arena, k);
    uint32_t c2 = arena.mk_church(2);
    uint32_t cur = arena.mk_app(arena.mk_var(0u), db_lift(arena, db_id(arena), static_cast<uint32_t>(s + 2)));
    for (int j = static_cast<int>(s) - 1; j >= 0; --j) {
        uint32_t app_j = arena.mk_app(arena.mk_var(static_cast<uint32_t>(j + 1)), arena.mk_var(0u));
        cur = arena.mk_app(arena.mk_lam(cur), app_j);
    }
    uint32_t inner = arena.mk_app(arena.mk_lam(cur), db_lift(arena, rk, 1u));
    return arena.mk_app(arena.mk_lam(inner), c2);
}

// Exact Sprint 60D/61D Witness: `utP0Contract = D (\x. (\y. x y) I)` (`ast_size == 13`)
inline uint32_t make_ut_p0_contract(TermArena& arena) {
    uint32_t d = db_d(arena);
    uint32_t id = db_id(arena);
    uint32_t eta_v0 = arena.mk_lam(arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)));
    uint32_t body = arena.mk_lam(arena.mk_app(eta_v0, id));
    return arena.mk_app(d, body);
}

// Exact Sprint 61D Spine Witness: `utSpineGtNB = \x. ((FC K) ((\y. (\z. y z) x) (FC I))) I` (`ast_size == 38`, 0 COMM, NF = I)
inline uint32_t make_ut_spine_gt_nb(TermArena& arena) {
    uint32_t fc_k = arena.mk_app(db_fc(arena), db_k(arena));
    uint32_t fc_i = arena.mk_app(db_fc(arena), db_id(arena));
    uint32_t lam_z = arena.mk_lam(arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)));
    uint32_t lam_y = arena.mk_lam(arena.mk_app(lam_z, arena.mk_var(1u)));
    uint32_t mid   = arena.mk_app(lam_y, fc_i);
    uint32_t outer = arena.mk_app(arena.mk_app(fc_k, mid), db_id(arena));
    return arena.mk_lam(outer);
}

inline uint32_t db_left_chain(TermArena& arena, size_t n, uint32_t v) {
    uint32_t cur = arena.mk_var(v);
    for (size_t i = 1; i < n; ++i) cur = arena.mk_app(cur, arena.mk_var(v));
    return cur;
}

inline uint32_t db_kv_nested_inner(TermArena& arena) {
    // \v0. (v1 (v2 (v3 (v4 v0)))) (v1 v0)
    uint32_t c = arena.mk_var(0u);
    c = arena.mk_app(arena.mk_var(4u), c);
    c = arena.mk_app(arena.mk_var(3u), c);
    c = arena.mk_app(arena.mk_var(2u), c);
    c = arena.mk_app(arena.mk_var(1u), c);
    uint32_t r = arena.mk_app(arena.mk_var(1u), arena.mk_var(0u));
    return arena.mk_lam(arena.mk_app(c, r));
}

// Exact Sprint 60E 38-Cell Zero-Church Coupled Twins (`ast_size == 44` each): `Cpl_H7jK1_ZeroC4e1` & `e2`
inline uint32_t make_cpl_h7jk1_zeroc4(TermArena& arena, uint32_t end_var) {
    uint32_t l5 = db_left_chain(arena, 5, 0u);
    uint32_t l3 = db_left_chain(arena, 3, 0u);
    uint32_t drv = arena.mk_lam(arena.mk_app(l5, arena.mk_app(arena.mk_var(0u), l3)));
    uint32_t d_arg = arena.mk_lam(arena.mk_app(arena.mk_var(0u), arena.mk_app(arena.mk_var(0u), arena.mk_var(end_var))));
    uint32_t body = db_lams(arena, 4, arena.mk_app(d_arg, db_kv_nested_inner(arena)));
    return arena.mk_app(drv, body);
}

inline uint32_t make_cpl_h7jk1_zeroc4e1(TermArena& arena) { return make_cpl_h7jk1_zeroc4(arena, 2u); }
inline uint32_t make_cpl_h7jk1_zeroc4e2(TermArena& arena) { return make_cpl_h7jk1_zeroc4(arena, 3u); }

// Exact Sprint 61E 50-Cell Iterated-Mycielski Coupled Family (`ast_size == 57`): `Cpl_H7jK1_IterMyc_n4e1`
inline uint32_t make_cpl_h7jk1_iter_myc_n4e1(TermArena& arena) {
    uint32_t l3 = db_left_chain(arena, 3, 0u);
    uint32_t l4 = db_left_chain(arena, 4, 0u);
    uint32_t l5 = db_left_chain(arena, 5, 0u);
    uint32_t drv = arena.mk_lam(
        arena.mk_app(l5, arena.mk_app(arena.mk_var(0u), arena.mk_app(l4, arena.mk_app(arena.mk_var(0u), l3))))
    );
    uint32_t c2 = arena.mk_church(2);
    uint32_t b4e1 = db_lams(arena, 4, arena.mk_app(arena.mk_app(c2, db_kv_nested_inner(arena)), arena.mk_var(1u)));
    return arena.mk_app(drv, b4e1);
}

inline uint32_t db_right_chain(TermArena& arena, size_t n, uint32_t v) {
    uint32_t cur = arena.mk_var(v);
    for (size_t i = 1; i < n; ++i) cur = arena.mk_app(arena.mk_var(v), cur);
    return cur;
}

inline uint32_t db_l_op(TermArena& arena) {
    return db_lams(arena, 2, arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)));
}

// =============================================================================
// Sprint 63B / 63D / 63E Closed-UTLC Verification Suite Constructors (Group I)
// =============================================================================

// Exact `make_kv_nested(k, c_num, end_idx)`:
// `lam^k (C_{c_num} (lam ((v1 (v2 (... (vk v0)))) (v1 v0))) v_{end_idx})`
inline uint32_t make_kv_nested(TermArena& arena, size_t k, size_t c_num, uint32_t end_idx) {
    uint32_t inner = arena.mk_var(0u);
    for (size_t v = k; v >= 1; --v) {
        inner = arena.mk_app(arena.mk_var(static_cast<uint32_t>(v)), inner);
    }
    uint32_t ap10 = arena.mk_app(arena.mk_var(1u), arena.mk_var(0u));
    uint32_t body = arena.mk_lam(arena.mk_app(inner, ap10));
    uint32_t cn   = arena.mk_church(c_num);
    uint32_t top  = arena.mk_app(arena.mk_app(cn, body), arena.mk_var(end_idx));
    return db_lams(arena, k, top);
}

// Exact Sprint 63B `O(log M)`-AST closed-UTLC `L^M(target)` via binary `C_2`-squaring of `L_OP`
inline uint32_t make_lm_sk_app(TermArena& arena, size_t M, uint32_t target) {
    size_t max_b = 0;
    for (size_t tmp = M; tmp > 1; tmp >>= 1) ++max_b;
    uint32_t cur = 0u;
    if ((M & (M - 1)) == 0) {
        cur = arena.mk_app(arena.mk_var(0u), db_lift(arena, target, static_cast<uint32_t>(max_b + 2)));
    } else {
        cur = db_lift(arena, target, static_cast<uint32_t>(max_b + 2));
        for (size_t b = 0; b <= max_b; ++b) {
            if (((M >> b) & size_t(1)) != 0) {
                cur = arena.mk_app(arena.mk_var(static_cast<uint32_t>(max_b - b)), cur);
            }
        }
    }
    for (int j = static_cast<int>(max_b) - 1; j >= 0; --j) {
        uint32_t ap_j = arena.mk_app(arena.mk_var(static_cast<uint32_t>(j + 1)), arena.mk_var(0u));
        cur = arena.mk_app(arena.mk_lam(cur), ap_j);
    }
    uint32_t l_op1 = db_lift(arena, db_l_op(arena), 1u);
    uint32_t inner = arena.mk_app(arena.mk_lam(cur), l_op1);
    return arena.mk_app(arena.mk_lam(inner), arena.mk_church(2));
}

// Generalized 3-way coupled driver: `(lam ((lam (((left_chain(a,1) right_chain(b,1)) (0 1)))) t_inner)) t_outer`
inline uint32_t make_cpl_3way_custom(
    TermArena& arena, uint32_t t_outer, uint32_t t_inner, size_t a = 5, size_t b = 3
) {
    uint32_t lca   = db_left_chain(arena, a, 1u);
    uint32_t rcb   = db_right_chain(arena, b, 1u);
    uint32_t ap_01 = arena.mk_app(arena.mk_var(0u), arena.mk_var(1u));
    uint32_t core  = arena.mk_app(arena.mk_app(lca, rcb), ap_01);
    uint32_t ap_in = arena.mk_app(arena.mk_lam(core), t_inner);
    return arena.mk_app(arena.mk_lam(ap_in), t_outer);
}

// Closed function `lam x. Cpl3way(x, t_inner)`
inline uint32_t make_cpl_3way_fn_of_arg(TermArena& arena, uint32_t t_inner, size_t a = 5, size_t b = 3) {
    uint32_t lca   = db_left_chain(arena, a, 1u);
    uint32_t rcb   = db_right_chain(arena, b, 1u);
    uint32_t ap_01 = arena.mk_app(arena.mk_var(0u), arena.mk_var(1u));
    uint32_t core  = arena.mk_app(arena.mk_app(lca, rcb), ap_01);
    return arena.mk_lam(arena.mk_app(arena.mk_lam(core), db_lift(arena, t_inner, 1u)));
}

// Closed combinator `C_2^s(fn_db)` (returns function `fn^{2^s}`)
inline uint32_t make_sq_c2_fn_only(TermArena& arena, uint32_t fn_db, size_t s) {
    uint32_t body = arena.mk_var(0u);
    for (int j = static_cast<int>(s) - 1; j >= 0; --j) {
        uint32_t ap_j = arena.mk_app(arena.mk_var(static_cast<uint32_t>(j + 1)), arena.mk_var(0u));
        body = arena.mk_app(arena.mk_lam(body), ap_j);
    }
    uint32_t inner = arena.mk_app(arena.mk_lam(body), db_lift(arena, fn_db, 1u));
    return arena.mk_app(arena.mk_lam(inner), arena.mk_church(2));
}

// Closed application `(C_2^s(fn_db)) arg_db`
inline uint32_t make_sq_c2_on_fn(TermArena& arena, uint32_t fn_db, size_t s, uint32_t arg_db) {
    uint32_t body = arena.mk_app(arena.mk_var(0u), db_lift(arena, arg_db, static_cast<uint32_t>(s + 2)));
    for (int j = static_cast<int>(s) - 1; j >= 0; --j) {
        uint32_t ap_j = arena.mk_app(arena.mk_var(static_cast<uint32_t>(j + 1)), arena.mk_var(0u));
        body = arena.mk_app(arena.mk_lam(body), ap_j);
    }
    uint32_t inner = arena.mk_app(arena.mk_lam(body), db_lift(arena, fn_db, 1u));
    return arena.mk_app(arena.mk_lam(inner), arena.mk_church(2));
}

// 63B Scaling Ladder: `Cpl3way(L^M(N4)_Sk, B3)` (`M = 16` has exact `ast_size == 114`!)
inline uint32_t make_cpl_3way_lm_sk_b3(TermArena& arena, size_t M) {
    uint32_t n4_e1 = make_kv_nested(arena, 4, 2, 1u);
    uint32_t lm_n4 = make_lm_sk_app(arena, M, n4_e1);
    uint32_t b3    = make_kv_nested(arena, 3, 2, 0u);
    return make_cpl_3way_custom(arena, lm_n4, b3, 5, 3);
}

// 63B Fan-Out Siege on `U_16`: `SqInner_UM16(s)` & `SqOuter_Cpl3way_UM16(s)`
inline uint32_t make_sq_inner_um16(TermArena& arena, size_t s) {
    uint32_t um16 = make_lm_sk_app(arena, 16, make_kv_nested(arena, 4, 2, 1u));
    uint32_t b3   = make_kv_nested(arena, 3, 2, 0u);
    return make_cpl_3way_custom(arena, make_sq_c2_fn_only(arena, um16, s), b3, 5, 3);
}

inline uint32_t make_sq_outer_cpl3way_um16(TermArena& arena, size_t s) {
    uint32_t um16      = make_lm_sk_app(arena, 16, make_kv_nested(arena, 4, 2, 1u));
    uint32_t cpl_fn_b3 = make_cpl_3way_fn_of_arg(arena, make_kv_nested(arena, 3, 2, 0u), 5, 3);
    return make_sq_c2_on_fn(arena, cpl_fn_b3, s, um16);
}

// 63B Fan-Out Siege on Breached `ExpRocket(5)`: `SqInner_BreachRK5(s)` & `SqOuter_BreachRK5(s)`
inline uint32_t make_sq_inner_breach_rk5(TermArena& arena, size_t s) {
    uint32_t rk5_a = make_exp_b_rocket(arena, 5);
    uint32_t rk5_b = make_exp_b_rocket(arena, 5);
    uint32_t n4_e1 = make_kv_nested(arena, 4, 2, 1u);
    uint32_t b3    = make_kv_nested(arena, 3, 2, 0u);
    return make_cpl_3way_custom(arena, make_sq_c2_on_fn(arena, rk5_a, s, n4_e1),
                                make_sq_c2_on_fn(arena, rk5_b, s, b3), 5, 3);
}

inline uint32_t make_sq_outer_breach_rk5(TermArena& arena, size_t s) {
    uint32_t rk5_a = make_exp_b_rocket(arena, 5);
    uint32_t rk5_b = make_exp_b_rocket(arena, 5);
    uint32_t n4_e1 = make_kv_nested(arena, 4, 2, 1u);
    uint32_t b3    = make_kv_nested(arena, 3, 2, 0u);
    uint32_t cpl_rk5_fn = arena.mk_lam(make_cpl_3way_custom(
        arena,
        arena.mk_app(db_lift(arena, rk5_a, 1u), arena.mk_var(0u)),
        arena.mk_app(db_lift(arena, rk5_b, 1u), db_lift(arena, b3, 1u)),
        5, 3
    ));
    return make_sq_c2_on_fn(arena, cpl_rk5_fn, s, n4_e1);
}

// 63D Regime-B & Multi-COMM `(H1)` Showcase:
// `utRegimeBMin = D (K I I)` (`ast == 14`, NF = `I`, `COMM == 0`)
inline uint32_t make_ut_regimeb_min(TermArena& arena) {
    return arena.mk_app(db_d(arena), arena.mk_app(arena.mk_app(db_k(arena), db_id(arena)), db_id(arena)));
}

// `utS509_Kx_I` (`ast == 29`, `COMM == 1`, exact Lean `RegimeBSubIntvAndParametricMultiCommH1.lean` L575)
inline uint32_t make_ut_s509_kx_i(TermArena& arena) {
    uint32_t c2    = arena.mk_church(2);
    uint32_t s509b = db_lams(arena, 2, arena.mk_app(arena.mk_var(1u), arena.mk_app(db_d(arena), arena.mk_lam(arena.mk_var(1u)))));
    uint32_t s509  = arena.mk_app(c2, s509b);
    uint32_t kx    = arena.mk_app(db_k(arena), arena.mk_var(0u));
    return arena.mk_lam(arena.mk_app(arena.mk_app(s509, kx), db_id(arena)));
}

// `utC_n_D_I(n) = C_n D I` (`ast == 2n + 11`, NF = `I`, exact `COMM == n - 1`)
inline uint32_t make_ut_cn_d_i(TermArena& arena, size_t n) {
    return arena.mk_app(arena.mk_app(arena.mk_church(n), db_d(arena)), db_id(arena));
}

// `utC_n_D_KXI(n) = C_n D (\x. K x I)` (`ast == 2n + 18`, NF = `I`, exact `COMM == n - 1`)
inline uint32_t make_ut_cn_d_kxi(TermArena& arena, size_t n) {
    uint32_t kxi = arena.mk_lam(arena.mk_app(arena.mk_app(db_k(arena), arena.mk_var(0u)), db_id(arena)));
    return arena.mk_app(arena.mk_app(arena.mk_church(n), db_d(arena)), kxi);
}

// 63E `20/20` Atlas Mirror Twins (`64` cells, `ast == 79` each!):
// Side A (1st e2-containing Side A onset at step 2,512): `Asym_L6R4_n4e1_n4e2`
inline uint32_t make_asym_l6r4_n4e1_n4e2(TermArena& arena) {
    uint32_t core  = arena.mk_app(db_left_chain(arena, 6, 1u), db_right_chain(arena, 4, 0u));
    uint32_t n4_e2 = make_kv_nested(arena, 4, 2, 2u);
    uint32_t n4_e1 = make_kv_nested(arena, 4, 2, 1u);
    return arena.mk_app(arena.mk_lam(arena.mk_app(arena.mk_lam(core), n4_e2)), n4_e1);
}

// Side B (active-e2 onset at step 2,094): `Asym_R4L6_n4e1_n4e2`
inline uint32_t make_asym_r4l6_n4e1_n4e2(TermArena& arena) {
    uint32_t core  = arena.mk_app(db_right_chain(arena, 4, 1u), db_left_chain(arena, 6, 0u));
    uint32_t n4_e2 = make_kv_nested(arena, 4, 2, 2u);
    uint32_t n4_e1 = make_kv_nested(arena, 4, 2, 1u);
    return arena.mk_app(arena.mk_lam(arena.mk_app(arena.mk_lam(core), n4_e2)), n4_e1);
}

// =============================================================================
// Sprint 65B / 65D / 65E Closed-UTLC Crucible Constructors (Group J / `--bench-sprint65`)
// =============================================================================

// 65B 4-way coupled driver (`boss1_wonline_bf_siege_audit.py` L384):
// `(lam ((lam (((left_chain(a,1) right_chain(b,1)) (left_chain(c,0) 1)))) (lift t_inner 1))) t_outer`
inline uint32_t make_cpl4way(
    TermArena& arena, uint32_t t_outer, uint32_t t_inner, size_t a = 5, size_t b = 4, size_t c = 3
) {
    uint32_t lca   = db_left_chain(arena, a, 1u);
    uint32_t rcb   = db_right_chain(arena, b, 1u);
    uint32_t lcc   = db_left_chain(arena, c, 0u);
    uint32_t rhs   = arena.mk_app(lcc, arena.mk_var(1u));
    uint32_t core  = arena.mk_app(arena.mk_app(lca, rcb), rhs);
    uint32_t ap_in = arena.mk_app(arena.mk_lam(core), db_lift(arena, t_inner, 1u));
    return arena.mk_app(arena.mk_lam(ap_in), t_outer);
}

// 65B Boss-1 World-Record `W = 40` Titan: `Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7, 3)`
inline uint32_t make_cpl3_l32_rk5n4_rk5b3_73(TermArena& arena) {
    uint32_t rk5_n4 = arena.mk_app(make_exp_b_rocket(arena, 5), make_kv_nested(arena, 4, 2, 1u));
    uint32_t l32    = make_lm_sk_app(arena, 32, rk5_n4);
    uint32_t rk5_b3 = arena.mk_app(make_exp_b_rocket(arena, 5), make_kv_nested(arena, 3, 2, 0u));
    return make_cpl_3way_custom(arena, l32, rk5_b3, 7, 3);
}

// 65B Boss-1 World-Record `max_1Q = 7` Titan: `Cpl4(L^64(rk6 N4), rk6 B3, 7, 4, 3)`
inline uint32_t make_cpl4_l64_rk6n4_rk6b3_743(TermArena& arena) {
    uint32_t rk6_n4 = arena.mk_app(make_exp_b_rocket(arena, 6), make_kv_nested(arena, 4, 2, 1u));
    uint32_t l64    = make_lm_sk_app(arena, 64, rk6_n4);
    uint32_t rk6_b3 = arena.mk_app(make_exp_b_rocket(arena, 6), make_kv_nested(arena, 3, 2, 0u));
    return make_cpl4way(arena, l64, rk6_b3, 7, 4, 3);
}

// 65D Arbitrary-Depth Nested `(H1)`: `C_{k_1+1} (C_{k_2+1} (... (C_{k_d+1} D) ...)) (\x. K x I)`
inline uint32_t make_nested_church_d_kxi(TermArena& arena, const std::vector<size_t>& ks) {
    uint32_t t = db_d(arena);
    for (size_t i = ks.size(); i > 0; --i) {
        t = arena.mk_app(arena.mk_church(ks[i - 1] + 1), t);
    }
    uint32_t kxi = arena.mk_lam(arena.mk_app(arena.mk_app(db_k(arena), arena.mk_var(0u)), db_id(arena)));
    return arena.mk_app(t, kxi);
}

// 65D Chained Regime-B `HIGH_B_GAP` Witness (`ast == 26`, exact `UT_EVO_325` from `ArbDepthNestedMultiCommH1AndChainedRegimeB.lean`!)
inline uint32_t make_ut_evo_325(TermArena& arena) {
    // [[[0, [0, [[[1], 0]]]]], [[[[1]], [[0], [[[1, 1]]]]], [0]]]
    uint32_t lam_v1   = arena.mk_lam(arena.mk_var(1u));
    uint32_t lam_body = arena.mk_lam(arena.mk_app(lam_v1, arena.mk_var(0u)));
    uint32_t lhs      = arena.mk_lam(arena.mk_app(arena.mk_var(0u), arena.mk_app(arena.mk_var(0u), lam_body)));
    uint32_t k_comb   = arena.mk_lam(arena.mk_lam(arena.mk_var(1u)));
    uint32_t id_comb  = arena.mk_lam(arena.mk_var(0u));
    uint32_t d_lift   = arena.mk_lam(arena.mk_lam(arena.mk_app(arena.mk_var(1u), arena.mk_var(1u))));
    uint32_t r_mid    = arena.mk_app(id_comb, d_lift);
    uint32_t rhs      = arena.mk_app(arena.mk_app(k_comb, r_mid), arena.mk_lam(arena.mk_var(0u)));
    return arena.mk_app(lhs, rhs);
}

// 65E Zero-Church `k`-nested body `lam^k ((\x. x (x v_{end_idx+1})) (\v0. (v1 (v2 ... (vk v0))) (v1 v0)))`
inline uint32_t make_zeroc_body(TermArena& arena, size_t k, uint32_t end_idx) {
    uint32_t inner = arena.mk_var(0u);
    for (size_t v = k; v >= 1; --v) {
        inner = arena.mk_app(arena.mk_var(static_cast<uint32_t>(v)), inner);
    }
    uint32_t ap10  = arena.mk_app(arena.mk_var(1u), arena.mk_var(0u));
    uint32_t step  = arena.mk_lam(arena.mk_app(inner, ap10));
    uint32_t d_arg = arena.mk_lam(arena.mk_app(arena.mk_var(0u), arena.mk_app(arena.mk_var(0u), arena.mk_var(end_idx + 1u))));
    return db_lams(arena, k, arena.mk_app(d_arg, step));
}

// 65E Atlas #23 Side A (`67`c / `ast == 81`, onset step 2,203): `Asym_L7R4_zc4e1_zc6e4`
inline uint32_t make_asym_l7r4_zc4e1_zc6e4(TermArena& arena) {
    uint32_t core = arena.mk_app(db_left_chain(arena, 7, 1u), db_right_chain(arena, 4, 0u));
    uint32_t zc64 = make_zeroc_body(arena, 6, 4u);
    uint32_t zc41 = make_zeroc_body(arena, 4, 1u);
    return arena.mk_app(arena.mk_lam(arena.mk_app(arena.mk_lam(core), zc64)), zc41);
}

// 65E Atlas #24 Side B (`67`c / `ast == 81`, onset step 7,817): `Asym_R4L7_zc4e1_zc6e4`
inline uint32_t make_asym_r4l7_zc4e1_zc6e4(TermArena& arena) {
    uint32_t core = arena.mk_app(db_right_chain(arena, 4, 1u), db_left_chain(arena, 7, 0u));
    uint32_t zc64 = make_zeroc_body(arena, 6, 4u);
    uint32_t zc41 = make_zeroc_body(arena, 4, 1u);
    return arena.mk_app(arena.mk_lam(arena.mk_app(arena.mk_lam(core), zc64)), zc41);
}

// 65E Pillar 3 `K_5` Cliff (`ast == 41`, onset step 2,761): `ZeroC_k5_d6_e1`
inline uint32_t make_zeroc_k5_d6_e1(TermArena& arena) {
    uint32_t drv = arena.mk_lam(db_left_chain(arena, 6, 0u));
    return arena.mk_app(drv, make_zeroc_body(arena, 5, 1u));
}

// 65E Pillar 1 `K_5` Frontier (`ast == 44`, onset step 4,926): `NestL_k5_d6_e2`
inline uint32_t make_nestl_k5_d6_e2(TermArena& arena) {
    uint32_t drv = arena.mk_lam(db_left_chain(arena, 6, 0u));
    return arena.mk_app(drv, make_kv_nested(arena, 5, 2, 2u));
}

// =============================================================================
// Sprint 68 Track 68F1 Group K Constructors (`CascUTLC_BF(k=1..10)`,
// `SubBumpBF(k2)`, `TinyChurchBF(k4, k8)`, `NB_S509_Casc(k=3..5)`,
// and Single-`L` `FixesGeOne` Showcase Terms!)
// =============================================================================

// Minimal recursive parser for exact Sprint 67B2 De Bruijn JSON terms:
//   `<uint>` -> Var(n), `[body]` -> Lam(body), `[f, a]` -> App(f, a)
inline uint32_t parse_db_json_rec(TermArena& arena, const char*& p) {
    auto skip_ws = [&]() {
        while (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n') ++p;
    };
    skip_ws();
    if (*p == '[') {
        ++p;
        uint32_t first = parse_db_json_rec(arena, p);
        skip_ws();
        if (*p == ',') {
            ++p;
            uint32_t second = parse_db_json_rec(arena, p);
            skip_ws();
            if (*p == ']') ++p;
            return arena.mk_app(first, second);
        }
        if (*p == ']') ++p;
        return arena.mk_lam(first);
    }
    uint32_t v = 0u;
    while (*p >= '0' && *p <= '9') {
        v = v * 10u + static_cast<uint32_t>(*p - '0');
        ++p;
    }
    return arena.mk_var(v);
}

inline uint32_t parse_db_json(TermArena& arena, const char* json_str) {
    const char* p = json_str;
    return parse_db_json_rec(arena, p);
}

// Exact Sprint 67B2 / 68B3 `CascUTLC_BF(k)` (`ast == 20k + 72` when `s == k, shift_w == 2, shift_cnt == 2`)
inline uint32_t make_casc_utlc_bf(
    TermArena& arena, size_t k, size_t s = 0, size_t shift_w = 2, size_t shift_cnt = 2
) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));

    uint32_t b0 = arena.mk_lam(arena.mk_app(
        arena.mk_var(env["E"] + 1u),
        arena.mk_app(arena.mk_app(arena.mk_var(env["L"] + 1u), arena.mk_var(env["FC"] + 1u)), arena.mk_var(0u))
    ));
    push_let("B0", b0);

    uint32_t s0 = 0u;
    if (shift_w == 1) {
        s0 = arena.mk_var(env["L"]);
    } else if (shift_w == 2) {
        s0 = arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"]));
    } else {
        s0 = arena.mk_app(arena.mk_var(env["C2"]), arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    }
    push_let("S0", s0);
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t bp = env["B" + std::to_string(i - 1)] + 1u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 1u;
        uint32_t bi = arena.mk_lam(arena.mk_app(
            arena.mk_var(bp),
            arena.mk_app(arena.mk_app(arena.mk_var(sp), arena.mk_var(bp)), arena.mk_var(0u))
        ));
        push_let("B" + std::to_string(i), bi);
    }
    uint32_t cur = arena.mk_var(0u);
    for (size_t q = 0; q < shift_cnt; ++q) {
        cur = arena.mk_app(arena.mk_var(env["E"] + 1u), cur);
    }
    push_let("F0", arena.mk_lam(arena.mk_app(arena.mk_var(env["B" + std::to_string(k)] + 1u), cur)));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) {
        uint32_t rhs = rhss.back();
        rhss.pop_back();
        body = arena.mk_app(arena.mk_lam(body), rhs);
    }
    return body;
}

// Exact Sprint 67B2 / 68B3 `NB_S509_Casc(k)` (`ast == 159, 179, 199` for `k = 3, 4, 5`)
inline uint32_t make_nb_s509_casc(TermArena& arena, size_t k) {
    uint32_t c2_t    = arena.mk_church(2);
    uint32_t l_op_t  = db_l_op(arena);
    uint32_t fc_t    = db_fc(arena);
    uint32_t d_t     = db_d(arena);
    uint32_t bump_fc = db_u_pr6(arena, db_fc(arena));
    uint32_t s509b   = db_lams(arena, 2, arena.mk_app(arena.mk_var(1u), arena.mk_app(db_d(arena), arena.mk_lam(arena.mk_var(1u)))));
    uint32_t ut_s509 = arena.mk_app(arena.mk_church(2), s509b);

    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", db_lift(arena, c2_t, static_cast<uint32_t>(env.size())));
    push_let("L",  db_lift(arena, l_op_t, static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, fc_t, static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, d_t, static_cast<uint32_t>(env.size())));
    push_let("B0", db_lift(arena, bump_fc, static_cast<uint32_t>(env.size())));
    push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t bp = env["B" + std::to_string(i - 1)] + 1u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 1u;
        uint32_t bi = arena.mk_lam(arena.mk_app(
            arena.mk_var(bp),
            arena.mk_app(arena.mk_app(arena.mk_var(sp), arena.mk_var(bp)), arena.mk_var(0u))
        ));
        push_let("B" + std::to_string(i), bi);
    }
    uint32_t f0 = arena.mk_lam(arena.mk_app(
        arena.mk_var(env["B" + std::to_string(k)] + 1u),
        arena.mk_app(arena.mk_var(env["FC"] + 1u), arena.mk_app(arena.mk_var(env["FC"] + 1u), arena.mk_var(0u)))
    ));
    push_let("F0", f0);
    for (size_t j = 1; j <= k; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t s509_l = db_lift(arena, ut_s509, static_cast<uint32_t>(env.size()) + 1u);
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(k)] + 1u), arena.mk_app(s509_l, arena.mk_var(0u)))
        ))
    );
    while (!rhss.empty()) {
        uint32_t rhs = rhss.back();
        rhss.pop_back();
        body = arena.mk_app(arena.mk_lam(body), rhs);
    }
    return body;
}

// Exact bit-identical Sprint 67B2 compact adversarial De Bruijn witnesses (`SubBumpBF` & `TinyChurchBF`)!
inline uint32_t make_subbump_bf_k2(TermArena& arena) {
    // SubBumpBF(k2,s4,w2,sc1,b0), exact ast == 94
    return parse_db_json(arena,
        "[[[[[[[[[[[[[0,0]],[[[[0,0]],[[5,[5,[5,[5,[[[[3,[[[7,4],3],0]]],[5,0]]]]]]],0]]]]],[[2,[[1,2],0]]]]],[2,[[[1,0]]]]]],[[1,[[[[[[[0,[0]]],[1]]],0]],0]]]]],[[[[[1]],0],[0]]]]],[[[1,[1,0]]]]]"
    );
}

inline uint32_t make_tinychurch_bf_k4(TermArena& arena) {
    // TinyChurchBF(k4,s4,w2,sc1), exact ast == 102
    return parse_db_json(arena,
        "[[[[[[[[[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]],[[[0,[3,[[[1,0]]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[[4,5],[[2,[4,0]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]"
    );
}

inline uint32_t make_tinychurch_bf_k8_sc1(TermArena& arena) {
    // TinyChurchBF(k8,s8,w2,sc1), exact ast == 104
    return parse_db_json(arena,
        "[[[[[[[[[2,[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]]],[[[0,[3,[[[1,0]]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[[4,4],[[2,[4,0]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]"
    );
}

inline uint32_t make_tinychurch_bf_k8_sc2(TermArena& arena) {
    // TinyChurchBF(k8,s8,w2,sc2), exact ast == 106
    return parse_db_json(arena,
        "[[[[[[[[[2,[1,[[0,[[[[[0,[6,2]],[[2,[[3,2],0]]]]]]]]]]],[[[0,[3,[[[1,0]]]]],[[2,[[[[[[[0,[0]]],[1]]],0]],0]]]]]],[[[[[0,0]],[[[[0,0]],[[[4,4],[[2,[4,[4,0]]]]],0]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]"
    );
}

// Single-`L` `FixesGeOne` Showcase Terms (closed UTLC, exact NF = `I`, exact known `COMM`)!
inline uint32_t make_ut_c2x5_d_kxi(TermArena& arena) {
    return make_nested_church_d_kxi(arena, {1, 1, 1, 1, 1}); // COMM == 31, NF == I
}

inline uint32_t make_ut_warbler4_d_kxi(TermArena& arena) {
    // W B (W B (W B (W B D))) (\x. K x I), COMM == 15, NF == I
    std::unordered_map<std::string, uint32_t> empty, env;
    env["W"]   = arena.parse_named("\\f x. f x x", empty);
    env["B"]   = arena.parse_named("\\f g x. f (g x)", empty);
    env["D"]   = db_d(arena);
    env["KXI"] = arena.parse_named("\\x. (\\a b. a) x (\\z. z)", empty);
    return arena.parse_named("W B (W B (W B (W B D))) KXI", env);
}

inline uint32_t make_ut_sb_wb_wbd_kxi(TermArena& arena) {
    // S B (W B) (W B D) (\x. K x I), COMM == 5, NF == I
    std::unordered_map<std::string, uint32_t> empty, env;
    env["S"]   = arena.parse_named("\\x y z. x z (y z)", empty);
    env["B"]   = arena.parse_named("\\f g x. f (g x)", empty);
    env["W"]   = arena.parse_named("\\f x. f x x", empty);
    env["D"]   = db_d(arena);
    env["KXI"] = arena.parse_named("\\x. (\\a b. a) x (\\z. z)", empty);
    return arena.parse_named("S B (W B) (W B D) KXI", env);
}

inline uint32_t make_ut_wb_sb_wb_wbd_kxi(TermArena& arena) {
    // W B (S B (W B) (W B D)) (\x. K x I), COMM == 11, NF == I
    std::unordered_map<std::string, uint32_t> empty, env;
    env["S"]   = arena.parse_named("\\x y z. x z (y z)", empty);
    env["B"]   = arena.parse_named("\\f g x. f (g x)", empty);
    env["W"]   = arena.parse_named("\\f x. f x x", empty);
    env["D"]   = db_d(arena);
    env["KXI"] = arena.parse_named("\\x. (\\a b. a) x (\\z. z)", empty);
    return arena.parse_named("W B (S B (W B) (W B D)) KXI", env);
}

// =============================================================================
// Sprint 69 Track 69F2 Group L1 Closed-UTLC Highway #5 (`PieceSLP`) Constructors
// Exact 1:1 AST parity with `in4in_gpu_slab_rs v0.9.3` (`src/benchmarks.rs`)!
// =============================================================================

inline uint32_t make_bump_bf1(TermArena& arena) {
    uint32_t e1 = db_lift(arena, db_ut_exp_lam(arena), 1u);
    uint32_t l1 = db_lift(arena, db_l_op(arena), 1u);
    uint32_t f1 = db_lift(arena, db_fc(arena), 1u);
    return arena.mk_lam(arena.mk_app(e1, arena.mk_app(arena.mk_app(l1, f1), arena.mk_var(0u))));
}

inline uint32_t make_bump_bf2(TermArena& arena) {
    uint32_t fc1 = db_lift(arena, db_fc(arena), 1u);
    uint32_t l1  = db_lift(arena, db_l_op(arena), 1u);
    uint32_t e1  = db_lift(arena, db_ut_exp_lam(arena), 1u);
    return arena.mk_lam(arena.mk_app(fc1, arena.mk_app(arena.mk_app(l1, e1), arena.mk_var(0u))));
}

inline uint32_t make_bump_bf1_inv(TermArena& arena) {
    uint32_t l1  = db_lift(arena, db_l_op(arena), 1u);
    uint32_t e1  = db_lift(arena, db_ut_exp_lam(arena), 1u);
    uint32_t fc1 = db_lift(arena, db_fc(arena), 1u);
    return arena.mk_lam(arena.mk_app(arena.mk_app(l1, e1), arena.mk_app(fc1, arena.mk_var(0u))));
}

// 1. Heterogeneous 2-Bump Thue-Morse Comb `ThueMorseComb_BF(k, s, shift_w, shift_cnt)`
inline uint32_t make_thue_morse_comb_casc(
    TermArena& arena, size_t k, size_t s = 0, size_t shift_w = 2, size_t shift_cnt = 2
) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));
    push_let("B0", db_lift(arena, make_bump_bf1(arena), static_cast<uint32_t>(env.size())));
    push_let("A0", db_lift(arena, make_bump_bf2(arena), static_cast<uint32_t>(env.size())));

    uint32_t s0 = (shift_w == 1)
        ? arena.mk_var(env["L"])
        : arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"]));
    push_let("S0", s0);
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t bp = env["B" + std::to_string(i - 1)] + 1u;
        uint32_t ap = env["A" + std::to_string(i - 1)] + 1u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 1u;
        uint32_t bi = arena.mk_lam(arena.mk_app(
            arena.mk_var(bp),
            arena.mk_app(arena.mk_app(arena.mk_var(sp), arena.mk_var(ap)), arena.mk_var(0u))
        ));
        push_let("B" + std::to_string(i), bi);

        uint32_t bp2 = env["B" + std::to_string(i - 1)] + 1u;
        uint32_t ap2 = env["A" + std::to_string(i - 1)] + 1u;
        uint32_t sp2 = env["S" + std::to_string(i - 1)] + 1u;
        uint32_t ai = arena.mk_lam(arena.mk_app(
            arena.mk_var(ap2),
            arena.mk_app(arena.mk_app(arena.mk_var(sp2), arena.mk_var(bp2)), arena.mk_var(0u))
        ));
        push_let("A" + std::to_string(i), ai);
    }
    uint32_t cur = arena.mk_var(0u);
    for (size_t q = 0; q < shift_cnt; ++q) cur = arena.mk_app(arena.mk_var(env["E"] + 1u), cur);
    push_let("F0", arena.mk_lam(arena.mk_app(arena.mk_var(env["B" + std::to_string(k)] + 1u), cur)));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// 2. Aperiodic Fibonacci 2-Bump Comb `FibComb_BF(k, s, shift_cnt)`
inline uint32_t make_fib_comb_casc(
    TermArena& arena, size_t k, size_t s = 0, size_t shift_cnt = 2
) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));
    push_let("B0", db_lift(arena, make_bump_bf1(arena), static_cast<uint32_t>(env.size())));
    push_let("B1", db_lift(arena, make_bump_bf2(arena), static_cast<uint32_t>(env.size())));
    push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    push_let("S1", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    for (size_t i = 2; i <= k; ++i) {
        uint32_t s1i = env["S" + std::to_string(i - 1)] + 1u;
        uint32_t s2i = env["S" + std::to_string(i - 2)] + 1u;
        push_let("S" + std::to_string(i),
                 arena.mk_lam(arena.mk_app(arena.mk_var(s1i), arena.mk_app(arena.mk_var(s2i), arena.mk_var(0u)))));
    }
    for (size_t i = 2; i <= k; ++i) {
        uint32_t b1i = env["B" + std::to_string(i - 1)] + 1u;
        uint32_t b2i = env["B" + std::to_string(i - 2)] + 1u;
        uint32_t sii = env["S" + std::to_string(i - 1)] + 1u;
        push_let("B" + std::to_string(i),
                 arena.mk_lam(arena.mk_app(
                     arena.mk_var(b1i),
                     arena.mk_app(arena.mk_app(arena.mk_var(sii), arena.mk_var(b2i)), arena.mk_var(0u))
                 )));
    }
    uint32_t cur = arena.mk_var(0u);
    for (size_t q = 0; q < shift_cnt; ++q) cur = arena.mk_app(arena.mk_var(env["E"] + 1u), cur);
    push_let("F0", arena.mk_lam(arena.mk_app(arena.mk_var(env["B" + std::to_string(k)] + 1u), cur)));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// 3. Irregular-Weight Subset-Sum Cascade `SS_AltCasc(weights, s, shift_cnt, bump_alt)`
inline uint32_t make_subset_sum_casc(
    TermArena& arena, const std::vector<size_t>& weights, size_t s, size_t shift_cnt = 2, bool bump_alt = true
) {
    size_t max_w = 1;
    for (size_t w : weights) if (w > max_w) max_w = w;
    size_t max_bit = 0, tmp = 2 * max_w;
    while (tmp > 0) { ++max_bit; tmp >>= 1; }

    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L0", db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));
    for (size_t b = 1; b < max_bit; ++b) {
        uint32_t lp = env["L" + std::to_string(b - 1)] + 1u;
        push_let("L" + std::to_string(b),
                 arena.mk_lam(arena.mk_app(arena.mk_var(lp), arena.mk_app(arena.mk_var(lp), arena.mk_var(0u)))));
    }
    push_let("G0", db_lift(arena, make_bump_bf1(arena), static_cast<uint32_t>(env.size())));
    for (size_t idx0 = 0; idx0 < weights.size(); ++idx0) {
        size_t idx = idx0 + 1;
        size_t sh = 2 * weights[idx0];
        uint32_t gp = env["G" + std::to_string(idx - 1)] + 1u;
        uint32_t cur = arena.mk_var(gp);
        for (size_t b = 0; b < max_bit; ++b) {
            if (((sh >> b) & 1u) != 0u) {
                cur = arena.mk_app(arena.mk_var(env["L" + std::to_string(b)] + 1u), cur);
            }
        }
        uint32_t gp_cur0 = arena.mk_app(arena.mk_var(gp), arena.mk_app(cur, arena.mk_var(0u)));
        uint32_t gi_body = (bump_alt && ((idx & 1u) == 1u))
            ? arena.mk_app(db_lift(arena, make_bump_bf2(arena), static_cast<uint32_t>(env.size() + 1u)), gp_cur0)
            : gp_cur0;
        push_let("G" + std::to_string(idx), arena.mk_lam(gi_body));
    }
    uint32_t xcur = arena.mk_var(0u);
    for (size_t q = 0; q < shift_cnt; ++q) xcur = arena.mk_app(arena.mk_var(env["E"] + 1u), xcur);
    push_let("F0", arena.mk_lam(arena.mk_app(arena.mk_var(env["G" + std::to_string(weights.size())] + 1u), xcur)));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// 4. Signed & Nested `BFLW` Commutator Comb `BFLW_SignedComb_v1(k, s)` (variant=1) & `v0` (variant=0)
inline uint32_t make_bflw_comm_comb_casc(
    TermArena& arena, size_t k, size_t s = 0, uint8_t variant = 1u
) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2",  arena.mk_church(2));
    push_let("L",   db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",   db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC",  db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",   db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));
    push_let("B1",  db_lift(arena, make_bump_bf1(arena), static_cast<uint32_t>(env.size())));
    push_let("B1I", db_lift(arena, make_bump_bf1_inv(arena), static_cast<uint32_t>(env.size())));

    if (variant == 0u) {
        push_let("U",  arena.mk_app(arena.mk_var(env["L"]), arena.mk_var(env["B1"])));
        push_let("UI", arena.mk_app(arena.mk_var(env["L"]), arena.mk_var(env["B1I"])));
        push_let("V",  arena.mk_app(arena.mk_var(env["L"]), arena.mk_var(env["U"])));
        push_let("VI", arena.mk_app(arena.mk_var(env["L"]), arena.mk_var(env["UI"])));
        uint32_t a4 = arena.mk_app(arena.mk_var(env["VI"] + 1u), arena.mk_var(0u));
        uint32_t a3 = arena.mk_app(arena.mk_var(env["UI"] + 1u), a4);
        uint32_t a2 = arena.mk_app(arena.mk_var(env["V"]  + 1u), a3);
        uint32_t a1 = arena.mk_app(arena.mk_var(env["U"]  + 1u), a2);
        push_let("B0", arena.mk_lam(a1));
        uint32_t l_idx = env["L"] + 1u;
        push_let("S0", arena.mk_lam(arena.mk_app(arena.mk_var(l_idx), arena.mk_app(arena.mk_var(l_idx), arena.mk_app(arena.mk_var(l_idx), arena.mk_var(0u))))));
        for (size_t i = 1; i < k; ++i) {
            push_let("S" + std::to_string(i),
                     arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
        }
        for (size_t i = 1; i <= k; ++i) {
            uint32_t bp = env["B" + std::to_string(i - 1)] + 1u;
            uint32_t sp = env["S" + std::to_string(i - 1)] + 1u;
            push_let("B" + std::to_string(i),
                     arena.mk_lam(arena.mk_app(arena.mk_var(bp), arena.mk_app(arena.mk_app(arena.mk_var(sp), arena.mk_var(bp)), arena.mk_var(0u)))));
        }
    } else {
        push_let("B0", arena.mk_var(env["B1"]));
        push_let("I0", arena.mk_var(env["B1I"]));
        push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
        for (size_t i = 1; i < k; ++i) {
            push_let("S" + std::to_string(i),
                     arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
        }
        for (size_t i = 1; i <= k; ++i) {
            uint32_t bp = env["B" + std::to_string(i - 1)] + 1u;
            uint32_t ip = env["I" + std::to_string(i - 1)] + 1u;
            uint32_t sp = env["S" + std::to_string(i - 1)] + 1u;
            push_let("B" + std::to_string(i),
                     arena.mk_lam(arena.mk_app(arena.mk_var(bp), arena.mk_app(arena.mk_app(arena.mk_var(sp), arena.mk_var(ip)), arena.mk_var(0u)))));
            uint32_t bp2 = env["B" + std::to_string(i - 1)] + 1u;
            uint32_t ip2 = env["I" + std::to_string(i - 1)] + 1u;
            uint32_t sp2 = env["S" + std::to_string(i - 1)] + 1u;
            push_let("I" + std::to_string(i),
                     arena.mk_lam(arena.mk_app(arena.mk_var(ip2), arena.mk_app(arena.mk_app(arena.mk_var(sp2), arena.mk_var(bp2)), arena.mk_var(0u)))));
        }
    }
    uint32_t ve = env["E"] + 1u;
    push_let("F0", arena.mk_lam(arena.mk_app(
        arena.mk_var(env["B" + std::to_string(k)] + 1u),
        arena.mk_app(arena.mk_var(ve), arena.mk_app(arena.mk_var(ve), arena.mk_var(0u)))
    )));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// 5. Ultra-Compact Mixed Church-Triple Witness `TinyChurchMixed_v0(k_mode, s_mode)`
inline uint32_t make_tiny_church_mixed_v0(TermArena& arena, uint8_t k_mode, uint8_t s_mode) {
    bool use_c4 = (k_mode >= 4u || s_mode >= 4u);
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    if (use_c4) push_let("C4", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["C2"])));
    push_let("E", db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    uint32_t depth = static_cast<uint32_t>(env.size());

    uint32_t c2_5 = env["C2"] + 5u;
    uint32_t b_next = arena.mk_lam(arena.mk_app(
        arena.mk_var(3u), arena.mk_app(arena.mk_app(arena.mk_var(4u), arena.mk_var(2u)), arena.mk_var(0u))
    ));
    uint32_t a_next = arena.mk_lam(arena.mk_app(
        arena.mk_var(2u), arena.mk_app(arena.mk_app(arena.mk_var(4u), arena.mk_var(3u)), arena.mk_var(0u))
    ));
    uint32_t sp = arena.mk_lam(arena.mk_app(
        arena.mk_var(0u),
        db_lams(arena, 4, arena.mk_app(
            arena.mk_app(arena.mk_app(arena.mk_var(0u), arena.mk_app(arena.mk_var(c2_5), arena.mk_var(3u))), b_next),
            a_next
        ))
    ));
    uint32_t s0 = arena.mk_app(arena.mk_var(env["C2"]), db_lift(arena, db_l_op(arena), depth));
    uint32_t b0 = db_lift(arena, make_bump_bf1(arena), depth);
    uint32_t a0 = db_lift(arena, make_bump_bf2(arena), depth);
    uint32_t p0 = arena.mk_lam(arena.mk_app(
        arena.mk_app(arena.mk_app(arena.mk_var(0u), db_lift(arena, s0, 1u)), db_lift(arena, b0, 1u)),
        db_lift(arena, a0, 1u)
    ));
    uint32_t pk = 0u;
    if (k_mode == 4u) {
        pk = arena.mk_app(arena.mk_app(arena.mk_var(env["C4"]), sp), p0);
    } else if (k_mode == 8u) {
        pk = arena.mk_app(arena.mk_app(arena.mk_var(env["C2"]), arena.mk_app(arena.mk_var(env["C4"]), sp)), p0);
    } else {
        pk = arena.mk_app(arena.mk_app(db_lift(arena, arena.mk_church(k_mode), depth), sp), p0);
    }

    uint32_t ve4 = env["E"] + 4u;
    uint32_t f0 = arena.mk_lam(arena.mk_app(
        arena.mk_var(2u), arena.mk_app(arena.mk_var(ve4), arena.mk_app(arena.mk_var(ve4), arena.mk_var(0u)))
    ));
    uint32_t c2_3 = env["C2"] + 3u;
    uint32_t fs = 0u;
    if (s_mode == 4u) {
        fs = arena.mk_app(arena.mk_app(arena.mk_var(env["C4"] + 3u), arena.mk_var(c2_3)), f0);
    } else if (s_mode == 8u) {
        fs = arena.mk_app(arena.mk_app(arena.mk_var(env["C4"] + 3u), arena.mk_var(env["C4"] + 3u)), f0);
    } else {
        fs = arena.mk_app(arena.mk_var(c2_3), arena.mk_app(arena.mk_var(c2_3), arena.mk_app(arena.mk_var(c2_3), f0)));
    }
    uint32_t d3 = db_lift(arena, db_d(arena), depth + 3u);
    uint32_t d4 = db_lift(arena, db_d(arena), depth + 4u);
    uint32_t cont = db_lams(arena, 3, arena.mk_app(
        d3, arena.mk_lam(arena.mk_app(d4, arena.mk_app(db_lift(arena, fs, 1u), arena.mk_var(0u))))
    ));
    uint32_t body = arena.mk_app(pk, cont);
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// =============================================================================
// Sprint 70 Track 70J1 Group M Closed-UTLC Constructors
// (`OpenBox2Lam_v1`, `OpenBox2Lam_v3`, `OpenBox2Lam_v3_I`, `Strad2/3_OpenBox`,
//  `dpn_f9_v5`, `dpn_f9_v9`, `AppTop_ZeroPot`, `Depth1_Boundary`)
// =============================================================================

inline uint32_t make_open_box_2lam(TermArena& arena, int var, size_t k, size_t s = 0) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));

    uint32_t h0 = 0u;
    if (var == 0) {
        h0 = db_lams(arena, 2, arena.mk_app(
            arena.mk_var(1u),
            arena.mk_app(arena.mk_var(env["E"] + 2u),
                         arena.mk_app(arena.mk_app(arena.mk_var(env["L"] + 2u), arena.mk_var(env["FC"] + 2u)), arena.mk_var(0u)))
        ));
    } else {
        h0 = db_lams(arena, 2, arena.mk_app(
            arena.mk_var(env["E"] + 2u),
            arena.mk_app(arena.mk_app(arena.mk_var(env["L"] + 2u), arena.mk_var(env["FC"] + 2u)),
                         arena.mk_app(arena.mk_var(1u), arena.mk_var(0u)))
        ));
    }
    push_let("H0", h0);
    push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t hp = env["H" + std::to_string(i - 1)] + 2u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 2u;
        push_let("H" + std::to_string(i), db_lams(arena, 2, arena.mk_app(
            arena.mk_app(arena.mk_var(hp), arena.mk_app(arena.mk_var(sp), arena.mk_app(arena.mk_var(hp), arena.mk_var(1u)))),
            arena.mk_var(0u)
        )));
    }
    uint32_t hk = env["H" + std::to_string(k)] + 1u;
    uint32_t i1 = db_lift(arena, db_id(arena), static_cast<uint32_t>(env.size()) + 1u);
    push_let("F0", arena.mk_lam(arena.mk_app(
        arena.mk_app(arena.mk_var(hk), i1),
        arena.mk_app(arena.mk_var(env["E"] + 1u), arena.mk_var(0u))
    )));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

inline uint32_t make_open_box_v3(TermArena& arena, size_t k, size_t s = 0, bool pure_i = false) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    if (!pure_i) push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));
    uint32_t h0 = 0u;
    if (pure_i) {
        push_let("B0", db_lift(arena, db_id(arena), static_cast<uint32_t>(env.size())));
        h0 = db_lams(arena, 3, arena.mk_app(
            arena.mk_var(2u), arena.mk_app(arena.mk_var(1u), arena.mk_app(arena.mk_var(env["B0"] + 3u), arena.mk_var(0u)))
        ));
    } else {
        h0 = db_lams(arena, 3, arena.mk_app(
            arena.mk_var(2u),
            arena.mk_app(arena.mk_var(1u),
                         arena.mk_app(arena.mk_var(env["E"] + 3u),
                                      arena.mk_app(arena.mk_app(arena.mk_var(env["L"] + 3u), arena.mk_var(env["FC"] + 3u)), arena.mk_var(0u))))
        ));
    }
    push_let("H0", h0);
    push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t hp = env["H" + std::to_string(i - 1)] + 3u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 3u;
        uint32_t inner = arena.mk_app(arena.mk_app(arena.mk_var(hp), arena.mk_var(2u)), arena.mk_var(1u));
        uint32_t outer = arena.mk_app(
            arena.mk_app(arena.mk_app(arena.mk_var(hp), arena.mk_var(2u)), arena.mk_app(arena.mk_var(sp), inner)),
            arena.mk_var(0u)
        );
        push_let("H" + std::to_string(i), db_lams(arena, 3, outer));
    }
    uint32_t hk = env["H" + std::to_string(k)] + 1u;
    uint32_t i1 = db_lift(arena, db_id(arena), static_cast<uint32_t>(env.size()) + 1u);
    push_let("F0", arena.mk_lam(arena.mk_app(
        arena.mk_app(arena.mk_app(arena.mk_var(hk), i1), i1),
        arena.mk_app(arena.mk_var(env["E"] + 1u), arena.mk_var(0u))
    )));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

inline uint32_t make_strad_openbox_v3(TermArena& arena, size_t k, size_t s = 0, size_t n_conj = 2) {
    if (s == 0) s = k;
    std::unordered_map<std::string, uint32_t> env;
    std::vector<uint32_t> rhss;
    auto push_let = [&](const std::string& nm, uint32_t rhs) {
        rhss.push_back(rhs);
        for (auto& kv : env) kv.second += 1u;
        env[nm] = 0u;
    };
    push_let("C2", arena.mk_church(2));
    push_let("L",  db_lift(arena, db_l_op(arena), static_cast<uint32_t>(env.size())));
    push_let("E",  db_lift(arena, db_ut_exp_lam(arena), static_cast<uint32_t>(env.size())));
    push_let("FC", db_lift(arena, db_fc(arena), static_cast<uint32_t>(env.size())));
    push_let("D",  db_lift(arena, db_d(arena), static_cast<uint32_t>(env.size())));

    uint32_t c = arena.mk_var(0u);
    for (size_t q = 0; q < n_conj; ++q) c = arena.mk_app(arena.mk_var(env["FC"] + 1u), c);
    c = arena.mk_app(db_lift(arena, make_bump_bf1(arena), static_cast<uint32_t>(env.size()) + 1u), c);
    for (size_t q = 0; q < n_conj; ++q) c = arena.mk_app(arena.mk_var(env["E"] + 1u), c);
    push_let("B0", arena.mk_lam(c));

    push_let("H0", db_lams(arena, 3, arena.mk_app(
        arena.mk_var(2u), arena.mk_app(arena.mk_var(1u), arena.mk_app(arena.mk_var(env["B0"] + 3u), arena.mk_var(0u)))
    )));
    push_let("S0", arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["L"])));
    for (size_t i = 1; i < k; ++i) {
        push_let("S" + std::to_string(i),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["S" + std::to_string(i - 1)])));
    }
    for (size_t i = 1; i <= k; ++i) {
        uint32_t hp = env["H" + std::to_string(i - 1)] + 3u;
        uint32_t sp = env["S" + std::to_string(i - 1)] + 3u;
        uint32_t inner = arena.mk_app(arena.mk_app(arena.mk_var(hp), arena.mk_var(2u)), arena.mk_var(1u));
        uint32_t outer = arena.mk_app(
            arena.mk_app(arena.mk_app(arena.mk_var(hp), arena.mk_var(2u)), arena.mk_app(arena.mk_var(sp), inner)),
            arena.mk_var(0u)
        );
        push_let("H" + std::to_string(i), db_lams(arena, 3, outer));
    }
    uint32_t hk = env["H" + std::to_string(k)] + 1u;
    uint32_t i1 = db_lift(arena, db_id(arena), static_cast<uint32_t>(env.size()) + 1u);
    push_let("F0", arena.mk_lam(arena.mk_app(
        arena.mk_app(arena.mk_app(arena.mk_var(hk), i1), i1),
        arena.mk_app(arena.mk_var(env["E"] + 1u), arena.mk_var(0u))
    )));
    for (size_t j = 1; j <= s; ++j) {
        push_let("F" + std::to_string(j),
                 arena.mk_app(arena.mk_var(env["C2"]), arena.mk_var(env["F" + std::to_string(j - 1)])));
    }
    uint32_t body = arena.mk_app(
        arena.mk_var(env["D"]),
        arena.mk_lam(arena.mk_app(
            arena.mk_var(env["D"] + 1u),
            arena.mk_app(arena.mk_var(env["F" + std::to_string(s)] + 1u), arena.mk_var(0u))
        ))
    );
    while (!rhss.empty()) { uint32_t rhs = rhss.back(); rhss.pop_back(); body = arena.mk_app(arena.mk_lam(body), rhs); }
    return body;
}

// Exact Sprint 69B4/69G3 STR=7 Champions (`dpn_f9_v5` ast=257 & `dpn_f9_v9` ast=294)!
inline uint32_t make_dpn_f9_v5(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[3,[[[9,[[5,[2,0]]]],0]]]],[[6,6],0]]],[[1,[4,[4,0]]]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,[0]],[0]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[8,2],[7,[[8,2],1]]],0]]]]]],[8,0]]],[7,0]]],[6,0]]],[5,0]]],[4,3]]],[[[[2,[1,[4,[[5,3],0]]]]]]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[0,0]]],[[[1,[1,0]]]]]"
    );
}

inline uint32_t make_dpn_f9_v9(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[[[[[[[3,[[[9,[[5,[2,0]]]],0]]]],[[[7,6],7],0]]],[[1,[4,[4,0]]]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,[0]],[0]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[3,2],[8,[[3,2],1]]],0]]]]]],[[[[[[9,2],[8,[[9,2],1]]],0]]]]]],[9,0]]],[8,0]]],[7,0]]],[6,0]]],[5,0]]],[4,3]]],[[[[2,[1,[4,[[5,3],0]]]]]]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]]],[[0,0]]]],[[[[0,[0]]],[1]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[0,0]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]"
    );
}

// =============================================================================
// Sprint 71 Track 71G1 Group N2/N3: Exact `70I1` Weapon 14 Breaker Class I & II ASTs
// (Verbatim De Bruijn JSON ASTs from `sprint_70/08_.../siege_25k_results.json` & verified logs)
// =============================================================================

// Breaker Class I (Asymmetric Free-End Clamp Trap under `se_dpn`, ast=440, d_max=34)
inline uint32_t make_w14_xover_se_dpn_3593(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[24,[[23,[1,0]]]]],[26,0]]],[25,[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[24,0]]],[23,0]]],[22,0]]],[[[[[0,0]],3],[20,0]]]],0]]],[[2,[0,0]]]]],[[2,[[18,1],0]]]]],[[2,[[17,3],[[[[[[[1]],0],[0]]],[1,[[[[[1,[1,0]]]],[[[[0,[21]]],[1]]]],0]]]]]]]]],[[[0],[[16,[[[[1]],0],[0]]],0]]]]],[[2,[[15,3],0]]]]],[[2,[[14,1],0]]]]],[[2,[[13,4],0]]]]],[[3,[[12,1],0]]]]],[[3,[[11,4],0]]]],0]]],[[2,[[9,1],0]]]]],[[2,[[8,3],0]]]]],[[2,[[7,1],0]]]]],[[[2,[[6,3],0]]],[[[[1,0]]],[[2,[[[[[1,[1,[1,[1,[1,0]]]]]]],[6,3]],0]]]]]]],[[2,[[5,1],0]]]]],[[[[[[[1]],0],[0]]],[1,[1,0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,1],0]]]],[0]],[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]],[[[[[0,[0]]],[1]]],0]]]]]],3]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],3],[[[1,0]]]]],[0]]],[0]]],[0]]],[0]]"
    );
}

// Breaker Class I (Asymmetric Free-End Clamp Trap under `FIFO`, ast=461, d_max=27)
inline uint32_t make_w14_xover_fifo_3611(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[19,[[[1,0],[1,0]]]]],[21,0]]],[[[[[[[[1]],0],[0]]],[11,[[[[[0,[0]]],[1]]],0]]]],0]]],[19,0]]],0]],[[2,[16,0]]]]],[[2,[[[[[1]],0],[0]],[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[2,[1,[2,0]]]]]],[[2,[3,[2,0]]]]]],[[[[3,[2,[3,0]]]],0]]]],[[[[3,[4,[3,0]]]],0]]]],[0]]],[[[[[[3,[0]],[0]],0]],[[[[[1,0]]],[[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]],0]]]]],[[[[[[[[[[[[1]],0],[0]]],[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[4,[1]]]],[[1]]]],[[[[[[[1,[1,0]]]]],[0]]],[0]]],[0]],[[[[[0,[0]]],[1]]],0]]]],[0]],0]],[[[[[[1,[[[[2,[[1]]],0],[0]]]],[[1,[[1,[[[1,0]]]],[[[2,[[0,[0]]]],[1]]]]],0]]]],[0]],0]]]]],[[0,0]]],[[[[[1]],0],[0]]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,[[[[[[[1]],0],4]],[1,[[[[[0,[0]]],[1]]],0]]]]]]]]]],[0]]],[[[[[[[[0,0]]],[1,[1,0]]]]],0]]]"
    );
}

// Breaker Class II (Self-Applicative All-Mode `[1, 2)`-Slot Trap under `se_dpn`/`FIFO`, ast=512, d_max=38)
inline uint32_t make_w14_xover_se_dpn_2943(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[28,[[[1,[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]],0]],[1,0]]]]],[31,0]]],[30,0]]],[29,0]]],[28,0]]],[[2,[[[[26,26],0]],0]]]]],[8]]],[[[[0,0]],[2,[[13,1],0]]]]]],[[[[3,[[14,4],1]],0]]]]],[[2,[[12,1],0]]]]],[[2,[[12,3],0]]]]],[[2,[[11,1],0]]]]],[[2,[[[[[1,[1,0]]]],[11,3]],0]]]]],[[2,[4,0]]]]],[[[[3,[[11,4],0]]],0]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[9,[[8,10],0]]]]],[[9,[[7,8],0]]]]],[12,0]]],[11,0]]],[[[0,0]],[10,0]]]],[9,0]]],[8,0]]],[7,0]]],[6,4]]],[[[[[[[1]],0],[0]]],[[[[[[[1,0]]],[[[[[[1,0]]],[[6,[[[[[[1,1],0]]],[[[[0,[0]]],[1]]]],0]]]],0]]],[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[[[[[1,0]]],[[[1,0]]]]]]],[1]]],0]]],0]]],[[[[[[[[[0,[0]]],[1]]],[0,[0]]]],[1]]],0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[[[1,0]]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]],0]],0]]],[[[[[0,[0]]],[1]]],0]]]]]],[[0,0]]]],[[[[[1]],0],[0]]]]],[[[1,0]]]]],0]],[[[1,[[1,1],[[1,0]]]]]]]"
    );
}

// Breaker Class II (All-Mode High-Residual `BandForm` Bypass under `FIFO`/`se_dpn`, ast=516, d_max=34)
inline uint32_t make_w14_xover_fifo_3321(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[26,[[27,[2,0]]]]],[[2,[3,0]]]]],[[2,16]]]],[[2,[3,0]]]]],[[2,[20,0]]]]],[20]]],[[[[3,[24,0]]],0]]]],[[2,[[12,[3,3]],0]]]]],[[2,[[11,1],0]]]]],[[2,[[[[[[0,0]],0]]],1]]]]],[[2,[[10,1],0]]]]],[[2,[[10,3],0]]]]],[[2,[[9,1],0]]]]],[[2,[[9,3],0]]]]],[[2,[[8,1],0]]]]],[[2,[[[[9,0]],3],0]]]]],[[2,[[7,[[2,0]]],0]]]]],[[8,[[0],[[11,1],0]]]]]],[[8,[[6,7],0]]]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[[[[[1,[1,[1,0]]]]],7],0]]],[6,5]]],[[[[[[[1]],0],[0]]],[[[[[[[1,0]]],[[[[[[[[1]],0],[0]]],[[[[[1]],0],[0]]]],[[[[[[[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]],1],0]]],[[[[0,[0]]],[1]]]],0]]]],0]],[[[[[0,[0]]],[1]]],0]]]]]],[[[[[[[1]],0],[0]]],[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[[0,[0]]],[1]]],[[[[0,[0]]],[1]]]]],0]]],[[[[[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]],[[0,[0]]]],[1]]],0]]]]]],[[0,0]]]],[[[[[1,0],[0]]],[1]]]]],[[[[[[5]],0],[[0,0]]],[[0,0]]]]]],[[[1,0]]]],[[[0,0]]]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]"
    );
}

// =============================================================================
// Sprint 73 Track 73F1 Group O2: Exact Verbatim De Bruijn ASTs for Highway #10+ Live GPU Suite
// (`evo_g5_1563`, H9 Exponential-Run Breakers `se4050` / `fi4733` / `ou457`, & `TC_S1Grow(k=16)`)
// =============================================================================

// `evo_g5_1563` [outer] (`71H1`/`72B1`/`72D1` deep B-guard chain champion, ast=62, d_max=11)
inline uint32_t make_evo_g5_1563(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[1,[[1,1],[[2,0]]]]]],[[[[[[[[[[[2,[1,0]]]]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[[[0,[0]]],[1]]],[[[[[1,[1,0]]]],[[[1,[1,0]]]]],0]]],0]]]]"
    );
}

// `H9_BREAK:se4050` (`w14_xover_se_dpn_4050`, `72B1`/`72D1` 532,629-run H9 breaker, ast=543, d_max=33)
inline uint32_t make_h9_break_se4050(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[1]],0],[0]]],[[[[[[[0,1],[0]],0]]],[[[[[[0,[[0],[0]]]],[1]]],0]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[17,[[[[[[[[[1]],0],[0]]],[[19,[2,[[[[[[[0,[[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[1]]]],[[[1,[[[0,0]],[1]]]]]],1]]],[[[[12],[1]]],0]]]],17]]]],[[[0,0]],[19,0]]]],[18,0]]],[[2,[[[17,0]],0]]]]],[[2,11]]]],[[2,[[15,1],[2,0]]]]]],[2,[[15,1],[2,0]]]]],[[2,[[13,1],[2,0]]]]]],[[2,[[12,3],[2,0]]]]]],[[2,[4,[2,0]]]]]],[[2,[[10,[3,3]],[2,0]]]]]],[[[[[[1,[1,[[1,0]]]]]],[[[1,[[0,1],[2,0]]]]]],9],[[2,[[9,1],[2,0]]]]]]],[[2,[[8,3],[2,0]]]]]],[[2,[[7,1],[2,0]]]]]],[[2,[[6,3],[2,0]]]]]],[[2,[[5,[[[0,0]],1]],[2,0]]]]]],[[[[[[[[[2],0]]],0],[0]]],[[[[[[1]],0],[[[[0,[0]]],[1]]]]],[7,[[[[[0,6]],[1]]],[[[[[0,[0]]],[1]]],0]]]]]]]]],[[[[[[[[[1]],0],[6]]],[[[[[[[[2,0]]]],0],[0]]],[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]],[[[[[0,[0]]],[1]]],[[[[[0,[0]]],[1]]],1]]]]],0]]]]],[[0,0]]]],[[[[[[[1]],1],0]],[0]]]]],[[[[[[[[[1]],0],[0]]],[[2,1],[[[[[0,[0]]],[1]]],0]]]]]]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]"
    );
}

// `H9_BREAK:fi4733` (`w14_xover_fifo_4733`, `72B1`/`72D1` 1,036,804-run H9 & H8 breaker, ast=434, d_max=33)
inline uint32_t make_h9_break_fi4733(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[22,[[23,[1,[[[[[3,[1,0]]]],[[2,1]]],6]]]]]],[26,0]]],[25,0]]],[24,0]]],[[[[[2,0]],[0]],[22,0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[2,[8,[[0],[2,1]]]],0]]]]],[[[[2,[8,[2,1]]],0]]]]],[[[[9,[8,[[[10,2],0]]]],0]]]]],[[[[0,0]]],[15,0]]]],[14,0]]],[13,0]]],[12,[[[0,0]],[[3,0]]]]]],[[[[0,0]],11],0]]],[10,0]]],[[1],[[[[1,0]]],8]]]],[[[1,[4,0]]]]]],[5,[[[0,0]]]]],0]]],[[4,[[[[[[[[[1,0]]],[[[[[[0,[0]]],[1]]],[[[[[1,[[[[[[[1]],0],[0]]],[1,[[[[[0,[0]]],[1]]],0]]]]]]],[[[[[1]],0],11]]],0]]]],0]],1],0]]]]],[[[[3],[[[[[[[[[[[0,0]],2],0],[[[2,1],0]]]]]],[[[1]],0]],[0]]]],[[[[[[0,[0]]],[1]],[[[0,[0]]],[1]]]],0]]]]],[[0,0]]]],0]],[[[[[0],[0,[0,0]]]],[1]]]]],[[[[[[[[[[[[1]],0],[0]]],[2,[[[[[0,[0]]],[1]]],0]]]]]],0],[0]]]]],[[[1,0]]]]],[[[1,[1,0]]]]]],[0]]],[0]]"
    );
}

// `H9_BREAK:ou457` (`w14_xover_outer_457`, `72B1`/`72D1` 24,586-run H9 breaker, ast=353, d_max=26)
inline uint32_t make_h9_break_ou457(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],[[1]]]],[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[[0,0]]],[[[[[[[[[[[[[15,[[16,[1,[[[[[1,[1,0]]]],[[[1,[[[0,0]],[1]]]]]],0]]]]]],[[17,17],0]]],[[[[1,[0]],[0]],[15,[15,0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],2],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]],[[[[[[3,2],[7,[[3,2],1]]],0]]]]]]],[[[[[[[[[[1]],0],[0]]],[[[[9,3],[8,[[9,3],2]]],1],[[[[[0,[0]]],[1]]],0]]]]]]]]],[11,0]]],[10,0]]],[9,0]]],[8,0]]],[7,5]]],[[[[2,[1,[4,0]]]]]]]],[[[[[[1,0]]],[[[[[[1,0]]],[[[[[1]],0],[0]]]],[[[[[0,[0]]],[1]]],0]]]],0]]]],[[[[[[[1]],0],[3,2]]],[[[[[1,0]]],[[[[0,[0]]],[1]]],0]]]]],[[0,0]]]],[[[[[1]],0],[0]]]]],[[[[[2,0]],0]]]]],[0,0]]],[[[1,[1,0]]]]]],[0]]],[0]]],[0]]"
    );
}

// `TC_S1Grow(k=16)` [lifo] (`71D1`/`72D1` exact regression anchor: `pn_hash = dfef740068a79e0c`, ast=137, d_max=15)
inline uint32_t make_tc_s1grow_k16(TermArena& arena) {
    return parse_db_json(arena,
        "[[[[[[[[[1,[1,[[0,[[[[[[[0,[[[[[1,0]]],[4,0]]]],[[3,[[4,2],0]]]],[[2,[[4,3],0]]]]]]]]]]]],[[[[0,[[[1,0]]]],[[[[[[[1]],0],[0]]],[[[[[1,0]]],[[[[0,[0]]],[1]]]],0]]]],[[[[[[0,[0]]],[1]]],[[[[[1,0]]],[[[[[1]],0],[0]]]],0]]]]]],[[[[[[0,0]],[[[[0,0]],[[[5,5],[[3,[5,[5,0]]]]],0]]]]]]]]],[[[[[1]],0],[0]]]]],[0,0]]],[[[1,[1,0]]]]]"
    );
}

// Top-level-APP (`phi(A_0)=phi(A_1)=0` ACTIVE!) Zero-Potential Stress Terms (`70C1` `AppTop_ZeroPot`)
inline uint32_t make_apptop_c2bump_d(TermArena& arena) {
    return arena.mk_app(db_d(arena), arena.mk_app(arena.mk_app(arena.mk_church(2), make_bump_bf1(arena)), db_d(arena)));
}

inline uint32_t make_apptop_c22bump_d(TermArena& arena) {
    uint32_t c22 = arena.mk_app(arena.mk_church(2), arena.mk_church(2));
    return arena.mk_app(db_d(arena), arena.mk_app(arena.mk_app(c22, make_bump_bf1(arena)), db_d(arena)));
}

inline uint32_t make_apptop_d_s509_bump(TermArena& arena) {
    uint32_t s509b   = db_lams(arena, 2, arena.mk_app(arena.mk_var(1u), arena.mk_app(db_d(arena), arena.mk_lam(arena.mk_var(1u)))));
    uint32_t ut_s509 = arena.mk_app(arena.mk_church(2), s509b);
    return arena.mk_app(db_d(arena), arena.mk_app(arena.mk_app(ut_s509, make_bump_bf1(arena)), db_d(arena)));
}

// `d_max = 1` Complete `Psi`-Coboundary & Cross-Depth `d_max = 2` Boundary Terms (`70B1`/`70C1`)
inline uint32_t make_depth1_ddi(TermArena& arena) {
    return arena.mk_app(db_d(arena), arena.mk_app(db_d(arena), db_id(arena)));
}

inline uint32_t make_depth1_tn_tm(TermArena& arena, size_t n, size_t m) {
    auto mk_t = [&](size_t k) {
        uint32_t cur = arena.mk_var(0u);
        for (size_t i = 1; i < k; ++i) cur = arena.mk_app(cur, arena.mk_var(0u));
        return arena.mk_lam(cur);
    };
    return arena.mk_app(mk_t(n), mk_t(m));
}

inline uint32_t make_depth1_c2_i_i(TermArena& arena) {
    return arena.mk_app(arena.mk_app(arena.mk_church(2), db_id(arena)), db_id(arena));
}

inline uint32_t make_diff_depth_comm(TermArena& arena) {
    // (\x. x x) (\a. \b. b b) -- d_max = 2, cross-depth COMM with Delta(g_w) = +1 != 0!
    uint32_t bb = arena.mk_app(arena.mk_var(0u), arena.mk_var(0u));
    return arena.mk_app(db_d(arena), arena.mk_lam(arena.mk_lam(bb)));
}

// Exact BLC Universal Self-Interpreter (`uni.blc`) + `towerify.py` encoding
inline std::string make_tower_blc(const std::string& inner_blc, size_t height) {
    static const char* UNI_BLC =
        "0101000110100000000101011000000000011110000101111110011110000101110011110000001111000010110110111001111100001111100001011110100111010010110011100001101100001011111000011111000011100110111101111100111101110110000110010001101000011010";
    static const char* CHURCH_TRUE  = "0000110";
    static const char* CHURCH_FALSE = "000010";
    static const char* LIST_NIL     = "000010";
    static const char* CONS_PREFIX  = "00010110";

    std::string cur = inner_blc;
    for (size_t h = 0; h < height; ++h) {
        std::string wrapped = "00" + cur;
        std::string encoded;
        encoded.reserve(wrapped.size() * 16 + 16);
        for (char bit : wrapped) {
            encoded += CONS_PREFIX;
            encoded += (bit == '0') ? CHURCH_TRUE : CHURCH_FALSE;
        }
        encoded += LIST_NIL;
        cur = std::string("01") + UNI_BLC + encoded;
    }
    return cur;
}

inline std::string flatlen_to_decimal(const FlatLen& v) {
    if (v.is_zero()) return "0";
    FlatLen cur = v;
    std::vector<uint32_t> chunks;
    while (!cur.is_zero()) {
        FlatLen q{};
        uint64_t rem = 0ULL;
        cur.div_rem_u64(1000000000ULL, q, rem);
        chunks.push_back(static_cast<uint32_t>(rem));
        cur = q;
    }
    std::string out = std::to_string(chunks.back());
    for (int i = static_cast<int>(chunks.size()) - 2; i >= 0; --i) {
        char buf[16];
        snprintf(buf, sizeof(buf), "%09u", chunks[static_cast<size_t>(i)]);
        out += buf;
    }
    return out;
}

// =============================================================================
// Host Memory Container for a Full `IN4IN-HW v0.7` Machine (CPU & GPU Mirror!)
// =============================================================================

struct MachineCaps {
    uint32_t l0_cap;
    uint32_t l0_bk_cap;
    uint32_t active_cap;
    uint32_t io_ring_cap;
    uint32_t rope_cap;
    uint32_t rope_memo_cap;
    uint32_t zmemo_cap;
    uint32_t cancel_cap;
    uint32_t orbit_cap;
    uint32_t base_pt_cap;
    uint32_t zentry_cap;
    uint32_t bit_cap;
    uint32_t bit_memo_cap;
    uint32_t big_limb_cap;
    uint32_t trans_cap;
    uint32_t jump_block_cap;
    // v0.7 Fixed-Slab `RankWordDAG` + `RangeTable_DAG` + `DagJumpNode` capacities (all power-of-2 hash tables!)
    uint32_t gc_rw_cap;
    uint32_t rt_rope_cap;
    uint32_t rt_ljump_cap;
    uint32_t rt_rec_cap;
    uint32_t rt_zero_memo_cap;
    uint32_t rt_eq_cap;
    uint32_t gc_k1_cap;
    uint32_t gc_word_ord_cap;
    uint64_t gc_max_total_ops;

    static MachineCaps standard() {
        return MachineCaps{
            131072u,    // l0_cap (4096 superblocks)
            65536u,     // l0_bk_cap
            131072u,    // active_cap (pow2)
            4096u,      // io_ring_cap (pow2)
            524288u,    // rope_cap
            1048576u,   // rope_memo_cap (pow2)
            1048576u,   // zmemo_cap (pow2)
            32768u,     // cancel_cap (pow2, 2-way flat seqlock)
            65536u,     // orbit_cap (pow2, 2-way flat seqlock)
            65536u,     // base_pt_cap
            2097152u,   // zentry_cap
            524288u,    // bit_cap
            1048576u,   // bit_memo_cap (pow2)
            131072u,    // big_limb_cap
            131072u,    // trans_cap (pow2)
            32768u,     // jump_block_cap (32K x 128B = 4 MiB for persistent JumpRope)
            262144u,    // gc_rw_cap (`rt_heads` = 524,288 x 8B = 4 MiB, -50% vs v0.7!)
            1048576u,   // rt_rope_cap (1M x 64B = 64 MiB; covers SqAlt5 688K with 0 soft-clears!)
            DAG_LJUMP_CACHE_CAP, // rt_ljump_cap (4096 x 32B = 128 KiB L2-hot!)
            524288u,    // rt_rec_cap (512K x 32B = 16 MiB; covers SqAlt5 104K with 0 flushes!)
            131072u,    // rt_zero_memo_cap (pow2, 4-way)
            65536u,     // rt_eq_cap (pow2, 4-way)
            16384u,     // gc_k1_cap (pow2)
            4096u,      // gc_word_ord_cap (pow2)
            1200000ULL  // gc_max_total_ops
        };
    }

    static MachineCaps compact() {
        return MachineCaps{
            32768u,     // l0_cap (1024 superblocks)
            16384u,     // l0_bk_cap
            32768u,     // active_cap
            2048u,      // io_ring_cap
            131072u,    // rope_cap
            262144u,    // rope_memo_cap
            262144u,    // zmemo_cap
            4096u,      // cancel_cap
            16384u,     // orbit_cap
            16384u,     // base_pt_cap
            262144u,    // zentry_cap
            131072u,    // bit_cap
            262144u,    // bit_memo_cap
            32768u,     // big_limb_cap
            32768u,     // trans_cap
            8192u,      // jump_block_cap
            32768u,     // gc_rw_cap (`rt_heads` = 65,536 x 8B = 512 KiB, -50% vs v0.7!)
            131072u,    // rt_rope_cap
            DAG_LJUMP_CACHE_CAP, // rt_ljump_cap (4096 x 32B = 128 KiB)
            65536u,     // rt_rec_cap
            16384u,     // rt_zero_memo_cap (pow2, 4-way)
            8192u,      // rt_eq_cap (pow2, 4-way)
            8192u,      // gc_k1_cap (pow2)
            2048u,      // gc_word_ord_cap (pow2)
            1200000ULL  // gc_max_total_ops
        };
    }

    // Dedicated high-L0 capacity slab strictly for 8-SM batched `uni_tower2` 50/50
    // (2.5M L0 slots with 0%-fragmentation single-slot freelist, 512K L0Bk, 1.25M Ropes,
    //  512K RangeTable_DAG -> ~4.2 GiB across 8 concurrent SMs out of 12 GiB VRAM;
    //  leaves `MachineCaps::standard()` 100% untouched for strict `v11` parity!)
    static MachineCaps tower2() {
        return MachineCaps{
            2621440u,   // l0_cap (81,920 x 32 slots; covers idx=39 peak 2,050,071 with headroom!)
            524288u,    // l0_bk_cap (covers idx=23 peak 347,442!)
            131072u,    // active_cap (pow2)
            2048u,      // io_ring_cap (pow2)
            1310720u,   // rope_cap (covers idx=39 peak 880,122!)
            2097152u,   // rope_memo_cap (pow2)
            262144u,    // zmemo_cap (pow2; IO=0 on all 50 uni_tower2, saves 38 MiB/slot!)
            8192u,      // cancel_cap (pow2)
            16384u,     // orbit_cap (pow2)
            16384u,     // base_pt_cap
            131072u,    // zentry_cap (IO=0 on all 50 uni_tower2, still >100x headroom!)
            65536u,     // bit_cap (max peak_bits <= 1,872 across all 50 uni_tower2, >35x headroom!)
            131072u,    // bit_memo_cap (pow2)
            32768u,     // big_limb_cap
            32768u,     // trans_cap (pow2)
            8192u,      // jump_block_cap
            1048576u,   // gc_rw_cap (1M DAG nodes -> 0 overflows across all 50 uni_tower2 cases!)
            1048576u,   // rt_rope_cap (1M DagRopes -> 0 soft clears across all 50 uni_tower2 cases!)
            DAG_LJUMP_CACHE_CAP, // rt_ljump_cap
            262144u,    // rt_rec_cap
            131072u,    // rt_zero_memo_cap (pow2)
            65536u,     // rt_eq_cap (pow2)
            16384u,     // gc_k1_cap (pow2)
            4096u,      // gc_word_ord_cap (pow2)
            4000000ULL  // gc_max_total_ops (covers idx=23/25/39 with 0 IO fallbacks!)
        };
    }
};

struct LeakAudit {
    uint32_t l0_live;
    uint32_t sb_live;
    uint32_t bk_live;
    uint32_t rope_live;
    uint32_t bit_live;
    uint32_t biglimb_live;
    uint32_t zentry_live;
    uint32_t basept_live;
    uint32_t jumpblock_live;
    bool all_zero() const {
        return l0_live == 0u && sb_live == 0u && bk_live == 0u &&
               rope_live == 0u && bit_live == 0u && biglimb_live == 0u &&
               zentry_live == 0u && basept_live == 0u && jumpblock_live == 0u;
    }
};

struct HostMachine {
    MachineCaps caps;
    std::vector<L0Slot>         l0_slots;
    std::vector<L0BkSlot>       l0_bk;
    std::vector<SuperblockMeta> sb_meta;
    SuperblockPoolCtrl          sb_ctrl{};
    std::vector<ActivePair>     active_ring;
    L0NetCtrl                   ctrl{};
    std::vector<GpuRingCell>    req_cells;
    GpuRingCtrl                 req_rc{};
    std::vector<GpuRingCell>    ack_cells;
    GpuRingCtrl                 ack_rc{};

    std::vector<L1RopeSlot>     ropes;
    std::vector<uint64_t>       rope_uids;
    SimpleSlabCtrl              rope_ctrl{};
    L1ModeCtrl                  mode_ctrl{};
    std::vector<uint64_t>       rope_memo;
    std::vector<ZMemoSlot>      zmemo_slots;
    std::vector<CancelSlot>     cancel_slots;
    std::vector<OrbitSlot>      orbit_slots;
    std::vector<BasePtSlot>     base_pts;
    SimpleSlabCtrl              bp_ctrl{};
    std::vector<ZEntrySlot>     zentries;
    SimpleSlabCtrl              ze_ctrl{};

    std::vector<L1BitSlot>           bits_hot;
    std::vector<L1BitAuxSlot>        bits_aux;
    std::vector<BigLimbSlot>         big_limbs;
    BigLimbCtrl                      big_ctrl{};
    std::vector<uint64_t>            bit_memo;
    std::vector<TransSlot>           trans_slots;
    BitCtrl                          bit_ctrl{};
    std::vector<LeftSpineJumpHeader> spine_jumps;
    std::vector<JumpBlockSlot>       jump_blocks;
    JumpBlockCtrl                    jump_ctrl{};

    // v0.8 Zero-POD Side Tables (`l0_origins` + `l0_rw`/`l0_bk_rw`) + v16 `l0_pots` (8B) & Fixed-Slab `RangeTable_DAG`
    std::vector<L0RwSlot>       l0_rw;
    std::vector<L0BkRwSlot>     l0_bk_rw;
    std::vector<uint32_t>       l0_origins;
    std::vector<L0PotSlot>      l0_pots;
    std::vector<RwNodeSlot>     gc_dag_nodes;
    std::vector<RwAffSlot>      gc_dag_affs;
    std::vector<uint64_t>       gc_dag_intern;
    std::vector<DagRopeSlot>    rt_ropes;
    std::vector<uint32_t>       rt_canon_parent;
    std::vector<uint64_t>       rt_rope_intern;
    std::vector<DagJumpNode>    rt_ljump_cache;
    std::vector<RtHeadSlot>     rt_heads;
    std::vector<RtRecSlot>      rt_recs;
    std::vector<uint32_t>       rt_gate_misses;
    std::vector<ZeroEvalSlot>   rt_zero_memo;
    std::vector<DagEqMemoSlot>  rt_eq_memo;
    std::vector<GcK1MemoSlot>   gc_k1_memo;
    std::vector<GcWordOrdSlot>  gc_word_ord;
    RtDagCtrl                   gc_ctrl{};
    RtDagView                   gc_view{};
    std::unique_ptr<RtDagScratch> gc_scratch;
    uint16_t                    host_dag_epoch = 0u;
    uint16_t                    host_intern_epoch = 0u;
    uint32_t                    host_rt_epoch = 0u;
    uint32_t                    host_rt_table_epoch = 0u;
    uint32_t                    host_memo_epoch = 0u;

    std::unique_ptr<L1WorkerScratch> scratch;
    L1Stats                     l1_stats{};
    WarpArena                   host_arena{};

    explicit HostMachine(MachineCaps c)
        : caps(c), gc_scratch(new RtDagScratch()), scratch(new L1WorkerScratch()) {
        l0_slots.resize(c.l0_cap);
        l0_bk.resize(c.l0_bk_cap);
        sb_meta.resize(c.l0_cap / SB_SLOTS);
        active_ring.resize(c.active_cap);
        req_cells.resize(c.io_ring_cap);
        ack_cells.resize(c.io_ring_cap);

        ropes.resize(c.rope_cap);
        rope_uids.resize(c.rope_cap);
        rope_memo.resize(c.rope_memo_cap);
        zmemo_slots.resize(c.zmemo_cap);
        cancel_slots.resize(c.cancel_cap);
        orbit_slots.resize(c.orbit_cap);
        base_pts.resize(c.base_pt_cap);
        zentries.resize(c.zentry_cap);

        bits_hot.resize(c.bit_cap);
        bits_aux.resize(c.bit_cap);
        big_limbs.resize(c.big_limb_cap);
        bit_memo.resize(c.bit_memo_cap);
        trans_slots.resize(c.trans_cap);
        spine_jumps.resize(c.bit_cap);
        jump_blocks.resize(c.jump_block_cap);

        l0_rw.resize(c.l0_cap);
        l0_bk_rw.resize(c.l0_bk_cap);
        l0_origins.resize(c.l0_cap, 0u);
        l0_pots.resize(c.l0_cap);
        gc_dag_nodes.resize(c.gc_rw_cap);
        gc_dag_affs.resize(c.gc_rw_cap);
        gc_dag_intern.resize(c.gc_rw_cap * 2u, 0ULL);
        rt_ropes.resize(c.rt_rope_cap);
        rt_canon_parent.resize(c.rt_rope_cap, 0u);
        rt_rope_intern.resize(c.rt_rope_cap * 2u, 0ULL);
        rt_ljump_cache.resize(c.rt_ljump_cap);
        rt_heads.resize(c.gc_rw_cap * 2u);
        rt_recs.resize(c.rt_rec_cap);
        rt_gate_misses.resize(c.gc_rw_cap * 2u, 0u);
        rt_zero_memo.resize(c.rt_zero_memo_cap);
        rt_eq_memo.resize(c.rt_eq_cap);
        gc_k1_memo.resize(c.gc_k1_cap);
        gc_word_ord.resize(c.gc_word_ord_cap);
        RtDagView::init_static_base_tables(rt_ropes.data(), rt_canon_parent.data());

        gc_view = RtDagView{
            gc_dag_nodes.data(), gc_dag_affs.data(), gc_dag_intern.data(),
            rt_ropes.data(), rt_canon_parent.data(), rt_rope_intern.data(),
            rt_ljump_cache.data(),
            rt_heads.data(), rt_recs.data(), rt_gate_misses.data(), rt_zero_memo.data(), rt_eq_memo.data(),
            gc_k1_memo.data(), gc_word_ord.data(),
            &gc_ctrl, gc_scratch.get(), nullptr
        };
        reset();
    }

    void reset(uint32_t lcp_mode = LCP_MODE_LAZY, uint32_t v04_flags = V16_MODE_SOUND) {
        std::memset(l0_slots.data(), 0, l0_slots.size() * sizeof(L0Slot));
        std::memset(l0_bk.data(), 0, l0_bk.size() * sizeof(L0BkSlot));
        std::memset(l0_origins.data(), 0, l0_origins.size() * sizeof(uint32_t));
        std::memset(l0_pots.data(), 0, l0_pots.size() * sizeof(L0PotSlot));
        std::memset(sb_meta.data(), 0, sb_meta.size() * sizeof(SuperblockMeta));
        sb_ctrl = SuperblockPoolCtrl{pack_aba64(0u, NULL_IDX), 0u, static_cast<uint32_t>(sb_meta.size()), 0u, 0u, 0u, 0u, 0u, 0u};
        std::memset(active_ring.data(), 0, active_ring.size() * sizeof(ActivePair));
        ctrl = L0NetCtrl{};
        ctrl.root_mate = EP_UNLINKED;
        ctrl.active_mask = caps.active_cap - 1u;
        ctrl.bk_cap = caps.l0_bk_cap;
        ctrl.bk_bump = 1u;
        ctrl.next_orig_id = 1u;
        ctrl.v04_flags = v04_flags;

        for (uint32_t i = 0u; i < caps.io_ring_cap; ++i) {
            req_cells[i] = GpuRingCell{i, 0u, 0u, IOMsg{}};
            ack_cells[i] = GpuRingCell{i, 0u, 0u, IOMsg{}};
        }
        req_rc = GpuRingCtrl{0ULL, 0ULL, caps.io_ring_cap - 1u, 0u, 0u, 0u, 0u, 0u};
        ack_rc = GpuRingCtrl{0ULL, 0ULL, caps.io_ring_cap - 1u, 0u, 0u, 0u, 0u, 0u};

        std::memset(ropes.data(), 0, ropes.size() * sizeof(L1RopeSlot));
        std::memset(rope_uids.data(), 0, rope_uids.size() * sizeof(uint64_t));
        L1StoreView::init_constants(ropes.data(), rope_uids.data());
        rope_ctrl = SimpleSlabCtrl{0ULL, 3u, caps.rope_cap, 0u, 0u, 0u, 0u};
        mode_ctrl = L1ModeCtrl{3ULL, lcp_mode, 0u, 0u, 0u};
        std::memset(rope_memo.data(), 0, rope_memo.size() * sizeof(uint64_t));
        std::memset(zmemo_slots.data(), 0, zmemo_slots.size() * sizeof(ZMemoSlot));
        std::memset(cancel_slots.data(), 0, cancel_slots.size() * sizeof(CancelSlot));
        std::memset(orbit_slots.data(), 0, orbit_slots.size() * sizeof(OrbitSlot));
        std::memset(base_pts.data(), 0, base_pts.size() * sizeof(BasePtSlot));
        bp_ctrl = SimpleSlabCtrl{0ULL, 1u, caps.base_pt_cap, 0u, 0u, 0u, 0u};
        std::memset(zentries.data(), 0, zentries.size() * sizeof(ZEntrySlot));
        ze_ctrl = SimpleSlabCtrl{0ULL, 1u, caps.zentry_cap, 0u, 0u, 0u, 0u};

        std::memset(bits_hot.data(), 0, bits_hot.size() * sizeof(L1BitSlot));
        std::memset(bits_aux.data(), 0, bits_aux.size() * sizeof(L1BitAuxSlot));
        BitSlabView::init_constants(bits_hot.data(), bits_aux.data());
        std::memset(big_limbs.data(), 0, big_limbs.size() * sizeof(BigLimbSlot));
        big_ctrl = BigLimbCtrl{0ULL, 1u, caps.big_limb_cap, 0u, 0u, 0u, 0u};
        std::memset(bit_memo.data(), 0, bit_memo.size() * sizeof(uint64_t));
        std::memset(trans_slots.data(), 0, trans_slots.size() * sizeof(TransSlot));
        bit_ctrl = BitCtrl{0ULL, 3ULL, 3u, caps.bit_cap, 0u, 0u, 0u, 0u};
        std::memset(spine_jumps.data(), 0, spine_jumps.size() * sizeof(LeftSpineJumpHeader));
        jump_ctrl = JumpBlockCtrl{0ULL, 1u, caps.jump_block_cap, 0u, 0u, 0u, 0u, spine_jumps.data(), jump_blocks.data()};

        // O(1) Epoch-Based Reset for `RankWordDAG` + `RangeTable_DAG` + `DagJumpNode`!
        if (gc_ctrl.has_canon_unions != 0u) {
            uint32_t lim = gc_ctrl.canon_dirty_max + 1u;
            if (lim > caps.rt_rope_cap) lim = caps.rt_rope_cap;
            std::memset(rt_canon_parent.data(), 0, lim * sizeof(uint32_t));
        }
        if (host_dag_epoch == 0xFFFFu) {
            std::memset(gc_dag_intern.data(), 0, gc_dag_intern.size() * sizeof(uint64_t));
            host_dag_epoch = 1u;
        } else {
            host_dag_epoch = static_cast<uint16_t>(host_dag_epoch + 1u);
        }
        if (host_intern_epoch == 0xFFFFu) {
            std::memset(rt_rope_intern.data(), 0, rt_rope_intern.size() * sizeof(uint64_t));
            host_intern_epoch = 1u;
        } else {
            host_intern_epoch = static_cast<uint16_t>(host_intern_epoch + 1u);
        }
        if (host_rt_epoch == 0xFFFFFFFFu) {
            std::memset(rt_zero_memo.data(),   0, rt_zero_memo.size() * sizeof(ZeroEvalSlot));
            std::memset(rt_eq_memo.data(),     0, rt_eq_memo.size() * sizeof(DagEqMemoSlot));
            std::memset(rt_ljump_cache.data(), 0, rt_ljump_cache.size() * sizeof(DagJumpNode));
            host_rt_epoch = 1u;
        } else {
            host_rt_epoch += 1u;
        }
        if (host_rt_table_epoch >= RT_EPOCH12_MASK) {
            std::memset(rt_heads.data(), 0, rt_heads.size() * sizeof(RtHeadSlot));
            std::memset(rt_gate_misses.data(), 0, rt_gate_misses.size() * sizeof(uint32_t));
            host_rt_table_epoch = 1u;
        } else {
            host_rt_table_epoch += 1u;
        }
        if (host_memo_epoch == 0xFFFFFFFFu) {
            std::memset(gc_k1_memo.data(),  0, gc_k1_memo.size() * sizeof(GcK1MemoSlot));
            std::memset(gc_word_ord.data(), 0, gc_word_ord.size() * sizeof(GcWordOrdSlot));
            host_memo_epoch = 1u;
        } else {
            host_memo_epoch += 1u;
        }
        gc_ctrl = RtDagCtrl{};
        gc_ctrl.dag_len          = 2u;
        gc_ctrl.dag_cap          = caps.gc_rw_cap;
        gc_ctrl.dag_mask         = static_cast<uint32_t>(gc_dag_intern.size() - 1u);
        gc_ctrl.rope_len         = DAG_ROPE_BASE_LEN;
        gc_ctrl.rope_cap         = caps.rt_rope_cap;
        gc_ctrl.rope_mask        = static_cast<uint32_t>(rt_rope_intern.size() - 1u);
        gc_ctrl.ljump_mask       = caps.rt_ljump_cap - 1u;
        gc_ctrl.ljump_len        = 0u;
        gc_ctrl.has_canon_unions = 0u;
        gc_ctrl.canon_dirty_max  = 0u;
        gc_ctrl.rt_heads_cap   = static_cast<uint32_t>(rt_heads.size());
        gc_ctrl.rt_rec_len     = 0u;
        gc_ctrl.rt_rec_cap     = caps.rt_rec_cap;
        gc_ctrl.zero_eval_mask = caps.rt_zero_memo_cap - 1u;
        gc_ctrl.eq_memo_mask   = caps.rt_eq_cap - 1u;
        gc_ctrl.k1_memo_mask   = caps.gc_k1_cap - 1u;
        gc_ctrl.word_ord_mask  = caps.gc_word_ord_cap - 1u;
        gc_ctrl.dag_epoch      = host_dag_epoch;
        gc_ctrl.intern_epoch   = host_intern_epoch;
        gc_ctrl.rt_epoch       = host_rt_epoch;
        gc_ctrl.rt_table_epoch = host_rt_table_epoch;
        gc_ctrl.memo_epoch     = host_memo_epoch;
        gc_ctrl.max_sym_used   = 1u;
        gc_ctrl.rw_active             = ((v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u) ? 1u : 0u;
        gc_ctrl.rt_dag_enabled        = ((v04_flags & V06_FLAG_RANGETABLE_DAG) != 0u) ? 1u : 0u;
        gc_ctrl.v14_comb_jump_enabled = ((v04_flags & V14_FLAG_COMB_ORBIT_JUMP) != 0u) ? 1u : 0u;
        gc_ctrl.max_total_ops         = caps.gc_max_total_ops;
        gc_ctrl.run1_lut[0]    = DAG_RID_ZERO;
        RtDagView::init_dag_base_nodes(gc_dag_nodes.data(), gc_dag_affs.data());
        gc_view.seed_dag_intern_prefix();

        scratch->lcp.in_use = 0u;
        l1_stats = L1Stats{};
        host_arena = WarpArena::empty();
    }

    L0NetView view() {
        BitSlabView bview{
            bits_hot.data(), bits_aux.data(),
            big_limbs.data(), &big_ctrl,
            bit_memo.data(), caps.bit_memo_cap - 1u,
            CtlTransView{trans_slots.data(), caps.trans_cap - 1u},
            &bit_ctrl,
            &jump_ctrl,
            scratch->r64_stk, scratch->lrun_stk, scratch->sh_stk,
            scratch->ver_stk, scratch->win_stk, scratch->sib_stk
        };
        L1StoreView l1view{
            ropes.data(), rope_uids.data(), &rope_ctrl, &mode_ctrl,
            rope_memo.data(), caps.rope_memo_cap - 1u,
            CtlZMemoView{zmemo_slots.data(), caps.zmemo_cap - 1u},
            CtlCancelView{cancel_slots.data(), caps.cancel_cap - 1u},
            CtlOrbitView{orbit_slots.data(), caps.orbit_cap - 1u},
            base_pts.data(), &bp_ctrl,
            zentries.data(), &ze_ctrl,
            bview,
            &scratch->lcp
        };
        RtDagView* gcv = ((ctrl.v04_flags & V05_FLAG_RANK_GRAMCUT) != 0u) ? &gc_view : nullptr;
        return L0NetView{
            l0_slots.data(), l0_bk.data(),
            sb_meta.data(), &sb_ctrl,
            active_ring.data(), &ctrl,
            req_cells.data(), &req_rc,
            ack_cells.data(), &ack_rc,
            l1view,
            l0_rw.data(), l0_bk_rw.data(), l0_origins.data(), l0_pots.data(), gcv, nullptr, nullptr
        };
    }

    template <bool SL>
    bool try_attach_acc_rw(L0NetViewT<SL>& v, uint32_t ep, uint32_t acc, int32_t acc_rw) {
        if (!ep_is_port(ep)) return false;
        uint32_t nid = ep_node(ep);
        uint32_t s = ep_slot(ep);
        if (s < 1u || s > 2u) return false;
        L0Slot& sl = v.l0_slots[nid];
        if (!tag_is_core(sl.tag())) return false;
        if (sl.bk_handle == 0u) {
            uint32_t w[8] = {0u, 0u, 0u, sl.aux, sl.aux2, 0u, 0u, 0u};
            w[s] = acc;
            int32_t old_traj_rw = (v.track_rw() && (sl.tag_flags & L0_FLAG_RW_NON_ID) != 0u) ? l0_rw[nid].rw[0] : RW_ID;
            int32_t rws[8] = {RW_ID, RW_ID, RW_ID, old_traj_rw, RW_ID, RW_ID, RW_ID, RW_ID};
            rws[s] = acc_rw;
            bool bk_rw_nz = false;
            sl.bk_handle = v.alloc_l0_bk_rw(w, rws, bk_rw_nz);
            sl.aux = 0u;
            sl.aux2 = 0u;
            sl.tag_flags = (sl.tag_flags & ~L0_FLAG_RW_NON_ID) |
                           L0_FLAG_NON_ID_BK |
                           (bk_rw_nz ? L0_FLAG_BK_RW_NON_ID : 0u);
            return true;
        }
        if (v.l0_bk[sl.bk_handle].w[s] == ROPE_ID) {
            v.l0_bk[sl.bk_handle].w[s] = acc;
            if (v.track_rw()) {
                if ((sl.tag_flags & L0_FLAG_BK_RW_NON_ID) != 0u) {
                    if (l0_bk_rw[sl.bk_handle].rw[s] != RW_ID) {
                        v.taint_rw();
                    } else {
                        l0_bk_rw[sl.bk_handle].rw[s] = acc_rw;
                    }
                } else if (acc_rw != RW_ID) {
                    for (uint32_t j = 0u; j < 8u; ++j) l0_bk_rw[sl.bk_handle].rw[j] = RW_ID;
                    l0_bk_rw[sl.bk_handle].rw[s] = acc_rw;
                    sl.tag_flags |= L0_FLAG_BK_RW_NON_ID;
                }
            }
            return true;
        }
        return false;
    }

    // Exact S8S10 Term Compiler with `RankWordDAG` shift + `v16` exact `phi(p)` potential propagation!
    uint32_t compile_term(const TermArena& arena, uint32_t root, bool all_lapp = false, bool root_nfrc = true, bool use_closed_box = false) {
        ctrl.d_max = arena.lam_depth(root);
        L0NetView v = view();
        FlatEraBuf era{scratch->era_ring, ERA_RING_MASK, 0u, 0u};
        std::vector<uint8_t> boxable;
        if (use_closed_box) boxable = arena.compute_boxable_lams(root, false);

        struct Joint {
            bool is_v;
            uint32_t id;
            bool pol;
            bool operator==(const Joint& o) const { return is_v == o.is_v && id == o.id && pol == o.pol; }
            bool operator<(const Joint& o) const {
                if (is_v != o.is_v) return is_v < o.is_v;
                if (id != o.id) return id < o.id;
                return pol < o.pol;
            }
        };

        struct Edge {
            Joint    to;
            uint32_t w;
            int32_t  w_rw;
        };

        std::map<Joint, std::vector<Edge>> adj;
        uint32_t vid_counter = 0u;

        auto vlink = [&](Joint a, Joint b, uint32_t w, int32_t w_rw) {
            uint32_t w_rev = v.l1.mk_rev_move(v.l1.retain_rope(w), l1_stats, era);
            adj[a].push_back(Edge{b, w, w_rw});
            adj[b].push_back(Edge{a, w_rev, rw_inv(w_rw)});
        };

        struct EncRes {
            Joint root_j;
            std::map<uint32_t, std::pair<Joint, int32_t>> fvs;
        };

        std::function<EncRes(uint32_t, uint32_t)> enc = [&](uint32_t t, uint32_t depth) -> EncRes {
            const TermNode& nd = arena.nodes[t];
            if (nd.kind == TermKind::Var) {
                Joint j1{true, ++vid_counter, false};
                Joint j2{true, ++vid_counter, false};
                vlink(j1, j2, ROPE_ID, RW_ID);
                EncRes r{j1, {}};
                r.fvs[nd.a] = {j2, 0};
                return r;
            }
            if (nd.kind == TermKind::Lam) {
                if (use_closed_box && t != root && t < boxable.size() && boxable[t] != 0u) {
                    uint32_t bid = v.alloc_core(host_arena, TAG_CLOSED_BOX, 0u, 0u, 0u, 0u, t);
                    v.pot_set(bid, static_cast<uint16_t>(depth), 0u, 0u, 0u);
                    return EncRes{Joint{false, ep_port(bid, 0u), true}, {}};
                }
                EncRes br = enc(nd.a, depth + 1u);
                uint32_t l = v.alloc_core(host_arena, TAG_LAM, 0u, 0u, 0u, 0u, 0u);
                v.pot_set(l, static_cast<uint16_t>(depth), static_cast<uint16_t>(depth + 1u), static_cast<uint16_t>(depth + 1u), 0u);
                vlink(Joint{false, ep_port(l, 2u), false}, br.root_j, ROPE_ID, RW_ID);
                auto it0 = br.fvs.find(0u);
                if (it0 != br.fvs.end()) {
                    int32_t cnt0 = it0->second.second;
                    uint32_t w0 = (cnt0 <= 0) ? ROPE_ID : v.l1.mk_bshift(0, cnt0, false, l1_stats, era);
                    int32_t w0_rw = (cnt0 <= 0 || !v.track_rw()) ? RW_ID : v.gc->dag_shift(cnt0);
                    vlink(Joint{false, ep_port(l, 1u), true}, it0->second.first, w0, w0_rw);
                } else {
                    uint32_t e = v.alloc_core(host_arena, TAG_ERA_NEG, 0u, 0u, 0u, 0u, 0u);
                    v.pot_set(e, static_cast<uint16_t>(depth + 1u), 0u, 0u, 0u);
                    vlink(Joint{false, ep_port(l, 1u), true}, Joint{false, ep_port(e, 0u), false}, ROPE_ID, RW_ID);
                }
                EncRes out{Joint{false, ep_port(l, 0u), true}, {}};
                for (const auto& kv : br.fvs) {
                    if (kv.first > 0u) out.fvs[kv.first - 1u] = {kv.second.first, kv.second.second + 1};
                }
                return out;
            }
            EncRes fr = enc(nd.a, depth);
            EncRes ar = enc(nd.b, depth);
            bool active = !all_lapp;
            uint32_t a = v.alloc_core(host_arena, active ? TAG_APP : TAG_LAPP, 0u, 0u, 0u, 0u, 0u);
            v.pot_set(a, static_cast<uint16_t>(depth), static_cast<uint16_t>(depth), static_cast<uint16_t>(depth), 0u);
            vlink(Joint{false, ep_port(a, active ? 0u : 2u), false}, fr.root_j, ROPE_ID, RW_ID);
            vlink(Joint{false, ep_port(a, 1u), false}, ar.root_j, ROPE_ID, RW_ID);
            EncRes out{Joint{false, ep_port(a, active ? 2u : 0u), true}, {}};
            for (const auto& kv : fr.fvs) {
                if (ar.fvs.find(kv.first) == ar.fvs.end()) out.fvs[kv.first] = kv.second;
            }
            for (const auto& kv : ar.fvs) {
                auto itf = fr.fvs.find(kv.first);
                if (itf != fr.fvs.end()) {
                    uint32_t oid = ctrl.next_orig_id;
                    uint32_t nxt = oid + 1u;
                    ctrl.next_orig_id = (nxt == 0u) ? 1u : nxt;
                    uint32_t dp = v.alloc_core(host_arena, TAG_DUP_NEG, 0u, 0u, 0u, ROPE_ID, oid);
                    v.pot_set(dp, static_cast<uint16_t>(depth), static_cast<uint16_t>(depth), static_cast<uint16_t>(depth), static_cast<uint16_t>(depth));
                    if (!root_nfrc) l0_slots[dp].tag_flags |= L0_FLAG_DUP_SOLO;
                    int32_t fcnt = itf->second.second;
                    int32_t acnt = kv.second.second;
                    uint32_t wf = (fcnt <= 0) ? ROPE_ID : v.l1.mk_bshift(0, fcnt, false, l1_stats, era);
                    int32_t wf_rw = (fcnt <= 0 || !v.track_rw()) ? RW_ID : v.gc->dag_shift(fcnt);
                    uint32_t wa = (acnt <= 0) ? ROPE_ID : v.l1.mk_bshift(0, acnt, false, l1_stats, era);
                    int32_t wa_rw = (acnt <= 0 || !v.track_rw()) ? RW_ID : v.gc->dag_shift(acnt);
                    vlink(Joint{false, ep_port(dp, 1u), true}, itf->second.first, wf, wf_rw);
                    vlink(Joint{false, ep_port(dp, 2u), true}, kv.second.first, wa, wa_rw);
                    out.fvs[kv.first] = {Joint{false, ep_port(dp, 0u), false}, 0};
                } else {
                    out.fvs[kv.first] = kv.second;
                }
            }
            return out;
        };

        EncRes rr = enc(root, 0u);
        if (root_nfrc) {
            uint32_t rd = v.alloc_core(host_arena, TAG_NFRC_NEG, 0u, 0u, 0u, 0u, 0u);
            v.pot_set(rd, 0u, 0u, 0u, 0u);
            vlink(Joint{false, EP_ROOT, false}, Joint{false, ep_port(rd, 1u), true}, ROPE_ID, RW_ID);
            vlink(Joint{false, ep_port(rd, 0u), false}, rr.root_j, ROPE_ID, RW_ID);
        } else {
            vlink(Joint{false, EP_ROOT, false}, rr.root_j, ROPE_ID, RW_ID);
        }

        auto ep_phi = [&](uint32_t ep) -> uint16_t {
            if (!ep_is_port(ep)) return 0u;
            uint32_t s = ep_slot(ep);
            return (s < 3u) ? l0_pots[ep_node(ep)].p[s] : 0u;
        };

        std::unordered_set<uint32_t> visited_eps;
        for (const auto& kv : adj) {
            Joint j = kv.first;
            if (j.is_v) continue;
            uint32_t ep1 = j.id;
            bool pol1 = j.pol;
            if (visited_eps.count(ep1)) continue;
            Joint prev = j;
            Joint curr = kv.second[0].to;
            uint32_t acc = v.l1.retain_rope(kv.second[0].w);
            int32_t acc_rw = kv.second[0].w_rw;
            while (curr.is_v) {
                const auto& nbrs = adj[curr];
                const Edge& pick = (nbrs[0].to == prev) ? nbrs[1] : nbrs[0];
                Joint nxt = pick.to;
                uint32_t ws = v.l1.retain_rope(pick.w);
                acc = v.l1.mk_cat_move(acc, ws, l1_stats, era, scratch->cat_ops, scratch->cat_vals);
                acc_rw = v.rw_cat(acc_rw, pick.w_rw);
                prev = curr;
                curr = nxt;
            }
            uint32_t ep2 = curr.id;
            visited_eps.insert(ep1);
            visited_eps.insert(ep2);
            uint16_t phi1 = ep_phi(ep1);
            uint16_t phi2 = ep_phi(ep2);
            if (v.pot_track_enabled() && ((ctrl.v04_flags & V16_FLAG_AUDIT_POTBAND) != 0u)) {
                v.pot_audit_wire_cold(phi1, phi2, acc);
            }
            if (acc == ROPE_ID) {
                v.check_rw_id_sync(acc, acc_rw);
                v.link(ep1, ep2);
            } else if (!try_attach_acc_rw(v, ep1, acc, acc_rw)) {
                uint32_t rev_acc = v.l1.mk_rev_move(v.l1.retain_rope(acc), l1_stats, era);
                int32_t rev_acc_rw = rw_inv(acc_rw);
                if (try_attach_acc_rw(v, ep2, rev_acc, rev_acc_rw)) {
                    era.push_rope(acc);
                    v.link(ep1, ep2);
                } else {
                    era.push_rope(rev_acc);
                    uint32_t m = v.alloc_mgr_rw(host_arena, pol1, acc, ROPE_ID, acc_rw, RW_ID);
                    v.pot_set(m, phi2, phi1, 0u, phi1);
                    v.link(ep1, ep_port(m, 1u));
                    v.link(ep_port(m, 0u), ep2);
                }
            } else {
                v.link(ep1, ep2);
            }
        }
        for (auto& kv : adj) {
            for (auto& e : kv.second) era.push_rope(e.w);
        }
        v.l1.drain_era(era);
        if ((ctrl.v04_flags & V12_FLAG_DEMAND_WALK) == 0u) {
            sb_retire_arena(host_arena, v.sb_meta, v.sb_ctrl);
        }
        return sb_ctrl.slot_live;
    }

    // Exact 1:1 port of Rust `v0.8.9` `compile_term_converged` (`AllLapp` + `ClosedBox` + balanced `bind_tree_converged`)
    uint32_t compile_term_converged(const TermArena& arena, uint32_t root) {
        L0NetView v0 = view();
        RtDagViewT<true> gcv_dw = gc_view.template to_mode<true>();
        L0NetViewT<true> v = v0.template to_mode<true>((v0.gc != nullptr) ? &gcv_dw : nullptr);
        FlatEraBuf era{scratch->era_ring, ERA_RING_MASK, 0u, 0u};
        auto boxable = arena.compute_boxable_lams(root, false);

        struct Frame { bool is_exit; uint32_t id; uint32_t sink_or_d; bool allow_box; };
        std::vector<std::vector<std::pair<uint32_t, uint32_t>>> env;
        std::vector<Frame> stk;
        stk.reserve(256);
        stk.push_back(Frame{false, root, EP_ROOT, false});

        std::function<void(uint32_t, const std::vector<std::pair<uint32_t, uint32_t>>&, size_t, size_t, uint32_t)> bind_tree =
            [&](uint32_t src, const std::vector<std::pair<uint32_t, uint32_t>>& uses, size_t lo, size_t hi, uint32_t bind_d) {
            size_t cnt = hi - lo;
            if (cnt == 0u) {
                uint32_t e = v.alloc_core(host_arena, TAG_ERA_NEG, 0u, 0u, 0u, 0u, 0u);
                v.link(src, ep_port(e, 0u));
            } else if (cnt == 1u) {
                uint32_t u_port  = uses[lo].first;
                uint32_t u_depth = uses[lo].second;
                int32_t shift_k = static_cast<int32_t>(u_depth - bind_d);
                if (shift_k > 0) {
                    uint32_t w = v.l1.mk_bshift(0, shift_k, false, l1_stats, era);
                    int32_t w_rw = v.track_rw() ? v.gc->dag_shift(shift_k) : RW_ID;
                    try_attach_acc_rw(v, src, w, w_rw);
                }
                v.link(src, u_port);
            } else {
                size_t mid = lo + (cnt >> 1);
                uint32_t oid = ctrl.next_orig_id++;
                if (ctrl.next_orig_id == 0u) ctrl.next_orig_id = 1u;
                uint32_t fk = v.alloc_core(host_arena, TAG_DUP_NEG, 0u, 0u, 0u, ROPE_ID, oid);
                l0_slots[fk].tag_flags |= L0_FLAG_DUP_SOLO;
                v.link(src, ep_port(fk, 0u));
                bind_tree(ep_port(fk, 1u), uses, lo, mid, bind_d);
                bind_tree(ep_port(fk, 2u), uses, mid, hi, bind_d);
            }
        };

        while (!stk.empty()) {
            Frame fr = stk.back();
            stk.pop_back();
            if (!fr.is_exit) {
                const TermNode& nd = arena.nodes[fr.id];
                if (nd.kind == TermKind::Var) {
                    size_t depth = env.size();
                    size_t slot = depth - 1u - static_cast<size_t>(nd.a);
                    env[slot].push_back({fr.sink_or_d, static_cast<uint32_t>(depth)});
                } else if (nd.kind == TermKind::Lam) {
                    if (fr.allow_box && fr.id < boxable.size() && boxable[fr.id] != 0u) {
                        uint32_t bid = v.alloc_core(host_arena, TAG_CLOSED_BOX, 0u, 0u, 0u, 0u, fr.id);
                        v.link(ep_port(bid, 0u), fr.sink_or_d);
                    } else {
                        uint32_t d = static_cast<uint32_t>(env.size());
                        uint32_t nid = v.alloc_core(host_arena, TAG_LAM, 0u, 0u, 0u, 0u, 0u);
                        v.link(ep_port(nid, 0u), fr.sink_or_d);
                        env.emplace_back();
                        stk.push_back(Frame{true, nid, d, false});
                        stk.push_back(Frame{false, nd.a, ep_port(nid, 2u), true});
                    }
                } else {
                    uint32_t nid = v.alloc_core(host_arena, TAG_LAPP, 0u, 0u, 0u, 0u, 0u);
                    v.link(ep_port(nid, 0u), fr.sink_or_d);
                    stk.push_back(Frame{false, nd.b, ep_port(nid, 1u), true});
                    stk.push_back(Frame{false, nd.a, ep_port(nid, 2u), true});
                }
            } else {
                auto uses = std::move(env.back());
                env.pop_back();
                bind_tree(ep_port(fr.id, 1u), uses, 0u, uses.size(), fr.sink_or_d + 1u);
            }
        }
        v.l1.drain_era(era);
        if ((ctrl.v04_flags & V12_FLAG_DEMAND_WALK) == 0u) {
            sb_retire_arena(host_arena, v.sb_meta, v.sb_ctrl);
        }
        return sb_ctrl.slot_live;
    }

    // Run full S8S10 reduction on CPU (Golden Reference using the exact shared `__host__ __device__` logic!)
    void run_cpu_golden(uint64_t max_commits) {
        L0NetView v = view();
        FlatEraBuf era{scratch->era_ring, ERA_RING_MASK, 0u, 0u};
        WarpArena cpu_arena = WarpArena::empty();
        while (true) {
            uint32_t avail = ctrl.active_tail - ctrl.active_head;
            bool slab_low =
                (sb_ctrl.sb_live + 16u >= sb_ctrl.sb_cap) ||
                (ctrl.bk_live + 256u >= ctrl.bk_cap) ||
                (rope_ctrl.live + 256u >= rope_ctrl.cap) ||
                (bit_ctrl.live + 256u >= bit_ctrl.cap) ||
                (ze_ctrl.live + 512u >= ze_ctrl.cap) ||
                (avail + 256u >= ctrl.active_mask);
            if (slab_low) {
                ctrl.error_code = 0xDEAD0002u;
                ctrl.halted = 0u;
                break;
            }
            if ((avail == 0u && ctrl.in_flight == 0u) || ctrl.u_commits >= max_commits || ctrl.error_code != 0u) {
                ctrl.halted = (avail == 0u && ctrl.in_flight == 0u && ctrl.error_code == 0u) ? 1u : 0u;
                break;
            }
            if (avail > 0u) {
                ActivePair pr = active_ring[(ctrl.active_head++) & ctrl.active_mask];
                if (l0_slots[pr.pos_id].is_live() && l0_slots[pr.neg_id].is_live()) {
                    v.step_pair(cpu_arena, pr.pos_id, pr.neg_id, 0u, l1_stats, era, scratch->cat_ops, scratch->cat_vals, scratch->eval_stk);
                }
                if (era.len() >= 1024u) v.l1.drain_era(era);
            }
            while (ctrl.in_flight > 0u) {
                IOMsg req{};
                if (v.ring_try_pop_single(req_cells.data(), &req_rc, req)) {
                    bool ans = false;
                    if (req.op_flags == IO_OP_BETA_REQ) {
                        ans = v.l1.eval_query_beta(req.arg0_rope, l1_stats, era, scratch->eval_stk);
                    } else if (req.op_flags == IO_OP_PAIR_REQ) {
                        ans = v.l1.eval_query_pair_post_stab(req.arg0_rope, req.arg1_rope, l1_stats, era, scratch->eval_stk);
                    }
                    IOMsg ack{ans ? IO_OP_ACK_TRUE : IO_OP_ACK_FALSE, req.wait_slot, 0u, 0u, req.epoch_seq, 0u, 0u, 0u};
                    v.ring_push_single(ack_cells.data(), &ack_rc, ack);
                }
                IOMsg ack{};
                while (v.ring_try_pop_single(ack_cells.data(), &ack_rc, ack)) {
                    ctrl.in_flight -= 1u;
                    v.step_wait_wake(cpu_arena, ack.wait_slot, ack.op_flags == IO_OP_ACK_TRUE,
                                     l1_stats, era, scratch->cat_ops, scratch->cat_vals);
                    if (era.len() >= 1024u) v.l1.drain_era(era);
                }
            }
        }
        v.l1.drain_era(era);
        sb_retire_arena(cpu_arena, v.sb_meta, v.sb_ctrl);
    }

    // Exact S8S10 Readback to BLC normal form (matches `layer0.rs::readback`)
    bool readback_blc(std::string& out_blc, size_t fuel = 2000000) {
        L0NetView v = view();
        FlatEraBuf era{scratch->era_ring, ERA_RING_MASK, 0u, 0u};
        TermArena out_arena;

        struct BitCanon {
            std::vector<uint32_t> reps;
            std::map<std::tuple<uint64_t, uint64_t, uint64_t>, std::vector<uint32_t>> buckets;
            BitCanon() {
                reps.push_back(BIT_EMPTY);
                buckets[{0ULL, 0ULL, 0ULL}].push_back(0u);
            }
            uint32_t intern(L0NetView& v, L1Stats& st, FlatEraBuf& era, uint32_t b) {
                if (b == BIT_EMPTY) return 0u;
                auto sig = std::make_tuple(v.l1.bits.length(b).hash64(), v.l1.bits.h1(b), v.l1.bits.h2(b));
                auto it = buckets.find(sig);
                if (it != buckets.end()) {
                    for (uint32_t cid : it->second) {
                        if (v.l1.bits.bit_eq_sync(reps[cid], b, st)) {
                            era.push_bit(b);
                            v.l1.drain_era(era);
                            return cid;
                        }
                    }
                }
                uint32_t id = static_cast<uint32_t>(reps.size());
                reps.push_back(b);
                buckets[sig].push_back(id);
                return id;
            }
            void release_all(L0NetView& v, FlatEraBuf& era) {
                for (uint32_t b : reps) era.push_bit(b);
                v.l1.drain_era(era);
            }
        };

        using Key = std::pair<int32_t, uint32_t>;
        using Ctx = std::vector<std::pair<Key, std::vector<uint32_t>>>;
        using Env = std::vector<std::pair<uint32_t, Ctx>>;

        BitCanon canon;
        std::map<std::tuple<uint32_t, int32_t, uint32_t>, Key> rb_cache;

        auto transport_ctx = [&](const Ctx& ctx, uint32_t w) -> Ctx {
            if (ctx.empty() || w == ROPE_ID) return ctx;
            Ctx out;
            out.reserve(ctx.size());
            for (const auto& kv : ctx) {
                auto ck = std::make_tuple(w, kv.first.first, kv.first.second);
                Key hit;
                auto it = rb_cache.find(ck);
                if (it != rb_cache.end()) {
                    hit = it->second;
                } else {
                    int32_t s2 = 0; uint32_t b2 = BIT_EMPTY;
                    v.l1.eval_point_sync(w, kv.first.first, canon.reps[kv.first.second], s2, b2, l1_stats, era, scratch->eval_stk);
                    uint32_t bid2 = canon.intern(v, l1_stats, era, b2);
                    hit = {s2, bid2};
                    rb_cache[ck] = hit;
                }
                out.push_back({hit, kv.second});
            }
            std::sort(out.begin(), out.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
            return out;
        };

        auto iv_key = [&](uint32_t traj) -> Key {
            auto ck = std::make_tuple(traj, 0, 0u);
            auto it = rb_cache.find(ck);
            if (it != rb_cache.end()) return it->second;
            int32_t s2 = 0; uint32_t b2 = BIT_EMPTY;
            v.l1.eval_point_sync(traj, 0, BIT_EMPTY, s2, b2, l1_stats, era, scratch->eval_stk);
            uint32_t bid2 = canon.intern(v, l1_stats, era, b2);
            Key hit{s2, bid2};
            rb_cache[ck] = hit;
            return hit;
        };

        auto step_out_rope = [&](uint32_t ep) -> uint32_t {
            if (!ep_is_port(ep)) return ROPE_ID;
            uint32_t nid = ep_node(ep), s = ep_slot(ep);
            const L0Slot& sl = l0_slots[nid];
            if (!tag_is_core(sl.tag()) || sl.bk_handle == 0u) return ROPE_ID;
            return v.l1.retain_rope(l0_bk[sl.bk_handle].w[s]);
        };

        auto get_mate = [&](uint32_t ep) -> uint32_t {
            if (ep == EP_ROOT) return ctrl.root_mate;
            if (ep_is_port(ep)) return l0_slots[ep_node(ep)].get_port(ep_slot(ep));
            return EP_UNLINKED;
        };

        bool ok = true;
        std::function<uint32_t(uint32_t, const Env&, Ctx, size_t)> go =
            [&](uint32_t ep, const Env& env, Ctx ctx, size_t rem) -> uint32_t {
            if (rem == 0 || !ok) { ok = false; return 0u; }
            uint32_t w_out = step_out_rope(ep);
            Ctx ctx1 = transport_ctx(ctx, w_out);
            era.push_rope(w_out);
            v.l1.drain_era(era);

            uint32_t nxt = get_mate(ep);
            while (ep_is_port(nxt)) {
                uint32_t nid = ep_node(nxt), s_in = ep_slot(nxt);
                const L0Slot& sl = l0_slots[nid];
                if (tag_is_mgr(sl.tag())) {
                    uint32_t fwd = v.l1.retain_rope(sl.aux);
                    uint32_t bwd = v.l1.retain_rope(sl.aux2);
                    if (s_in == 1u) {
                        uint32_t wm = v.l1.mk_cat_move(bwd, fwd, l1_stats, era, scratch->cat_ops, scratch->cat_vals);
                        ctx1 = transport_ctx(ctx1, wm);
                        era.push_rope(wm);
                        nxt = get_mate(ep_port(nid, 0u));
                    } else {
                        uint32_t rf = v.l1.mk_rev_move(fwd, l1_stats, era);
                        uint32_t rb = v.l1.mk_rev_move(bwd, l1_stats, era);
                        uint32_t wm = v.l1.mk_cat_move(rf, rb, l1_stats, era, scratch->cat_ops, scratch->cat_vals);
                        ctx1 = transport_ctx(ctx1, wm);
                        era.push_rope(wm);
                        nxt = get_mate(ep_port(nid, 1u));
                    }
                    v.l1.drain_era(era);
                } else break;
            }
            if (!ep_is_port(nxt)) { ok = false; return 0u; }
            uint32_t nid = ep_node(nxt), s_num = ep_slot(nxt);
            uint32_t w_out_in = step_out_rope(nxt);
            uint32_t w_in = v.l1.mk_rev_move(w_out_in, l1_stats, era);
            Ctx ctx2 = transport_ctx(ctx1, w_in);
            era.push_rope(w_in);
            v.l1.drain_era(era);

            const L0Slot& sl = l0_slots[nid];
            uint32_t tag = sl.tag();
            uint32_t traj = ROPE_ID;
            if (tag_is_dup(tag)) {
                traj = v.l1.retain_rope((sl.bk_handle != 0u) ? l0_bk[sl.bk_handle].w[3] : sl.aux);
            }

            uint32_t res = 0u;
            if (tag == TAG_NFRC_POS || tag == TAG_NFRC_NEG || tag == TAG_FRC) {
                res = go(ep_port(nid, (s_num == 0u) ? 1u : 0u), env, ctx2, rem - 1);
            } else if (tag == TAG_LAM && s_num == 0u) {
                Ctx inner_ctx;
                inner_ctx.reserve(ctx2.size());
                for (const auto& kv : ctx2) inner_ctx.push_back({{kv.first.first + 1, kv.first.second}, kv.second});
                Env nenv;
                nenv.reserve(env.size() + 1);
                nenv.push_back({nid, ctx2});
                nenv.insert(nenv.end(), env.begin(), env.end());
                uint32_t body = go(ep_port(nid, 2u), nenv, inner_ctx, rem - 1);
                res = out_arena.mk_lam(body);
            } else if (tag == TAG_LAM && s_num == 1u) {
                Ctx outer_v;
                for (const auto& kv : ctx2) {
                    if (kv.first.first >= 1) outer_v.push_back({{kv.first.first - 1, kv.first.second}, kv.second});
                }
                int found = -1;
                for (size_t i = 0; i < env.size(); ++i) {
                    if (env[i].first == nid && env[i].second == outer_v) { found = static_cast<int>(i); break; }
                }
                if (found < 0) { ok = false; res = 0u; }
                else res = out_arena.mk_var(static_cast<uint32_t>(found));
            } else if (tag == TAG_APP && s_num == 2u) {
                uint32_t f = go(ep_port(nid, 0u), env, ctx2, rem - 1);
                uint32_t a = go(ep_port(nid, 1u), env, ctx2, rem - 1);
                res = out_arena.mk_app(f, a);
            } else if (tag == TAG_LAPP && s_num == 0u) {
                uint32_t f = go(ep_port(nid, 2u), env, ctx2, rem - 1);
                uint32_t a = go(ep_port(nid, 1u), env, ctx2, rem - 1);
                res = out_arena.mk_app(f, a);
            } else if (tag_is_dup(tag) && (s_num == 1u || s_num == 2u)) {
                Key k = iv_key(traj);
                Ctx nctx = ctx2;
                bool found = false;
                for (auto& kv : nctx) {
                    if (kv.first == k) { kv.second.push_back(s_num); found = true; break; }
                }
                if (!found) {
                    nctx.push_back({k, {s_num}});
                    std::sort(nctx.begin(), nctx.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
                }
                res = go(ep_port(nid, 0u), env, nctx, rem - 1);
            } else if (tag_is_dup(tag) && s_num == 0u) {
                Key k = iv_key(traj);
                Ctx nctx = ctx2;
                int pos = -1;
                for (size_t i = 0; i < nctx.size(); ++i) {
                    if (nctx[i].first == k) { pos = static_cast<int>(i); break; }
                }
                if (pos < 0 || nctx[static_cast<size_t>(pos)].second.empty()) {
                    ok = false; res = 0u;
                } else {
                    uint32_t br = nctx[static_cast<size_t>(pos)].second.back();
                    nctx[static_cast<size_t>(pos)].second.pop_back();
                    if (nctx[static_cast<size_t>(pos)].second.empty()) nctx.erase(nctx.begin() + pos);
                    res = go(ep_port(nid, br), env, nctx, rem - 1);
                }
            } else {
                ok = false; res = 0u;
            }
            era.push_rope(traj);
            v.l1.drain_era(era);
            return res;
        };

        uint32_t root_id = go(EP_ROOT, {}, {}, fuel);
        canon.release_all(v, era);
        if (ok) out_blc = out_arena.to_blc(root_id);
        return ok;
    }

    // Complete Teardown & Exact Zero-Leak Audit Across ALL 8 Slabs!
    LeakAudit teardown_and_audit() {
        L0NetView v = view();
        FlatEraBuf era{scratch->era_ring, ERA_RING_MASK, 0u, 0u};

        // Drain any remaining IO messages if halted by commit cap (e.g. Omega(100k))
        IOMsg req{};
        while (v.ring_try_pop_single(req_cells.data(), &req_rc, req)) {
            if (req.op_flags == IO_OP_BETA_REQ) era.push_rope(req.arg0_rope);
            else if (req.op_flags == IO_OP_PAIR_REQ) { era.push_rope(req.arg0_rope); era.push_rope(req.arg1_rope); }
        }

        // Release every live L0 slot and all ropes owned by it!
        bool is_dw = ((ctrl.v04_flags & V12_FLAG_DEMAND_WALK) != 0u);
        uint32_t max_slots = is_dw ? sb_ctrl.sb_bump : (sb_ctrl.sb_bump * SB_SLOTS);
        if (max_slots > caps.l0_cap) max_slots = caps.l0_cap;
        for (uint32_t i = 0u; i < max_slots; ++i) {
            L0Slot sl = l0_slots[i];
            if (!sl.is_live()) continue;
            uint32_t tag = sl.tag();
            if (tag_is_mgr(tag)) {
                era.push_rope(sl.aux);
                era.push_rope(sl.aux2);
            } else if (tag_is_wait(tag)) {
                era.push_rope(sl.aux2);
                if (sl.bk_handle != 0u) {
                    const uint32_t* w = l0_bk[sl.bk_handle].w;
                    era.push_rope(w[0]); era.push_rope(w[1]); era.push_rope(w[2]); era.push_rope(w[3]);
                    era.push_rope(w[4]); era.push_rope(w[5]);
                    v.free_l0_bk(sl.bk_handle);
                }
            } else {
                if (sl.bk_handle != 0u) {
                    const uint32_t* w = l0_bk[sl.bk_handle].w;
                    era.push_rope(w[0]); era.push_rope(w[1]); era.push_rope(w[2]); era.push_rope(w[3]);
                    v.free_l0_bk(sl.bk_handle);
                } else if (tag_is_dup(tag)) {
                    era.push_rope(sl.aux);
                }
            }
            l0_slots[i].tag_flags = 0u;
            l0_slots[i].bk_handle = 0u;
            if (is_dw) {
                --sb_ctrl.slot_live;
            } else {
                arena_free_slot(v.sb_meta, v.sb_ctrl, i);
            }
            if (era.len() >= 1024u) v.l1.drain_era(era);
        }
        v.l1.drain_era(era);
        if (!is_dw) {
            sb_retire_arena(host_arena, v.sb_meta, v.sb_ctrl);
        }

        return LeakAudit{
            sb_ctrl.slot_live,
            sb_ctrl.sb_live,
            ctrl.bk_live,
            rope_ctrl.live,
            bit_ctrl.live,
            big_ctrl.live,
            ze_ctrl.live,
            bp_ctrl.live,
            jump_ctrl.live
        };
    }
};

// Pure-EAL readback for batched `tests_eal` GPU output (no managers/ropes, simple level-0 net!)
inline bool readback_pure_eal_net(
    const L0Slot* slots, uint32_t root_mate, std::string& out_blc, size_t fuel = 200000
) {
    TermArena arena;
    using Env = std::vector<std::pair<uint32_t, std::vector<uint32_t>>>;
    bool ok = true;

    auto get_m = [&](uint32_t ep) -> uint32_t {
        if (ep == EP_ROOT) return root_mate;
        if (ep_is_port(ep)) return slots[ep_node(ep)].ports[ep_slot(ep)];
        return EP_UNLINKED;
    };

    std::function<uint32_t(uint32_t, const Env&, std::vector<uint32_t>, size_t)> go =
        [&](uint32_t ep, const Env& env, std::vector<uint32_t> dup_stk, size_t rem) -> uint32_t {
        if (rem == 0 || !ok) { ok = false; return 0u; }
        uint32_t nxt = get_m(ep);
        if (!ep_is_port(nxt)) { ok = false; return 0u; }
        uint32_t nid = ep_node(nxt), s_num = ep_slot(nxt);
        uint32_t tag = slots[nid].tag();
        if (tag == TAG_NFRC_POS || tag == TAG_NFRC_NEG || tag == TAG_FRC) {
            return go(ep_port(nid, (s_num == 0u) ? 1u : 0u), env, dup_stk, rem - 1);
        }
        if (tag == TAG_LAM && s_num == 0u) {
            Env nenv;
            nenv.push_back({nid, dup_stk});
            nenv.insert(nenv.end(), env.begin(), env.end());
            uint32_t body = go(ep_port(nid, 2u), nenv, dup_stk, rem - 1);
            return arena.mk_lam(body);
        }
        if (tag == TAG_LAM && s_num == 1u) {
            for (size_t i = 0; i < env.size(); ++i) {
                if (env[i].first == nid) return arena.mk_var(static_cast<uint32_t>(i));
            }
            ok = false; return 0u;
        }
        if (tag == TAG_APP && s_num == 2u) {
            uint32_t f = go(ep_port(nid, 0u), env, dup_stk, rem - 1);
            uint32_t a = go(ep_port(nid, 1u), env, dup_stk, rem - 1);
            return arena.mk_app(f, a);
        }
        if (tag_is_dup(tag) && (s_num == 1u || s_num == 2u)) {
            dup_stk.push_back(s_num);
            return go(ep_port(nid, 0u), env, dup_stk, rem - 1);
        }
        if (tag_is_dup(tag) && s_num == 0u) {
            if (dup_stk.empty()) { ok = false; return 0u; }
            uint32_t br = dup_stk.back();
            dup_stk.pop_back();
            return go(ep_port(nid, br), env, dup_stk, rem - 1);
        }
        ok = false; return 0u;
    };

    uint32_t rid = go(EP_ROOT, {}, {}, fuel);
    if (ok) out_blc = arena.to_blc(rid);
    return ok;
}

} // namespace in4in
