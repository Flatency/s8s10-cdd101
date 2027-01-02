#![forbid(unsafe_code)]
//! Track 73E1: `IN4IN-HW` (`in4in_gpu_slab_rs` `v0.9.6`)
//!
//! Next-Generation Flagship Hardware-First Converged Flat-Slab Engine:
//! - 100% Safe (`#![forbid(unsafe_code)]`), Zero-Dependency, Zero-Heap-Per-Node
//! - Bit-for-bit preserved 10 GPU/ASIC POD struct widths (`FastL0Cell=32B`, `L0Slot=32B`,
//!   `L0BkSlot=32B`, `L1RopeSlot=64B`, `L1BitSlot=64B`, `L1BitAuxSlot=64B`, `BigLimbSlot=64B`,
//!   `ZEntrySlot=32B`, `BasePtSlot=8B`, `IOMsg=32B`) AND 4 `RangeTable_DAG` POD widths
//!   (`RtHead=8B`, `RtRecSlot=32B`, `DagRopeNode=64B`, `DagJumpNode=32B`) — `+0B`!
//! - `v0.9.6` Upgrades (`72D1` + `72E1` + `73E1`):
//!   - **Highway #10+ (`src/highway10.rs`) `SLPRope` + Underflow-Coalesced `SpineClause` +
//!     `λ_pos` Polarized Demand Slicing + `O(1)` Persistent PR #10 `ScreenArena` + `CascUTLC` Cure**:
//!     - Persistent hash-consed AVL-SLP binary rope (`SlpRopeStore`) with `O(log N)` split/concat/pow2,
//!       Mersenne-61 Karp-Rabin sound reject filter, and 100% deterministic zero-collision `exact_eq_sub`,
//!       solving symbolic `fi4733(k = 1..50)` (`2^{51}` alternating runs, `7 · 2^{50}` bits) in `< 2 ms`
//!       with bit-exact flat parity for `k = 1..8`!
//!     - Underflow-Coalesced `SpineClause` (monotone `0`-pop trace coalescing + exact `None` & `Some`
//!       zero-affine interval-union merging), collapsing `dChainWord(k)` from `2^k - (k-2)` shards to
//!       `k + 1` exact clauses and curing `72D1`'s `0^k`-ladder fragmentation (`w14_xover_se_dpn_4274`,
//!       `w14_xover_fifo_555`)!
//!     - `λ_pos` Polarized Demand Slicing (inspired by Accattoli–Sacerdoti Coen–Wu): exact positive-producer
//!       inverse cancellation (`u ; -u = Id`), zero-run fusion/cancellation, positive/negative bridge
//!       annihilation (`push0(k) ; +Bridge(m) = push0(k-1) ; m`, `-Bridge(m) ; pop0(k) = -m ; pop0(k-1)`),
//!       and dead-cut/memo slicing on `P–N` queries — collapsing `evo_g5_1563 [outer]` through `u = 4,000`!
//!     - Cures ALL 4 Highway #9 exponential-run breakers (`se4050`, `fi4733`, `ou457`, `li547`), ALL
//!       `W14` Class I & II breakers (`3593`, `3611`, `2943`, `3321`, `W14_ClassII_Se2943(s=0..6)`) up to
//!       `u = 4,000` (`0` aborts, `0` screen violations, `0` mismatches), cures `v0.9.5`'s honest caveat on
//!       `CascUTLC_BF(k=8) [lifo]` (`W_h8 = 260` -> flat `O(1)` clause width & low ops!), and preserves exact
//!       `TC_S1Grow(k=16) [lifo]` (`pn_hash = 0xdfef740068a79e0c`, `pn = 422, comm = 89`)!
//! - `v0.9.5` Upgrades (`71B1` + `70C1` + `70B1` + `70I1` + `70L1` + `69G3` + `PR #10` + `71F1`):
//!   - **Highway #8 (`71B1` + `69G3` + `70I1`) Multi-Slot Compact-Window `[s_lo, s_hi]` `BandSLP` (`src/highway8.rs`)**:
//!     Full 7-constructor `SlotBandNode` (`AtomicSlot`, `LiftSlot`, `ShiftSlot`, `PowSlot`, `CompSlot`,
//!     `ConjSlot`, unbounded `ResidualBand` with ZERO `cost <= 48` cliff!) + `O(1)` disjoint-slot
//!     commutation/dispatch + `lift(u);lift(v)=lift(u;v)` homomorphism fusion + `69G3` `O(log rem)`
//!     `FixedGermJump` (contracting/expanding `Cell`, `ZeroRay`, positive/negative `Ray`) +
//!     Budget-Dovetailed `DualViewH8` (`P0_R1 || M0`, `<= 2*min` ops, `0`-mismatch parity) +
//!     `PR #10` causal birth-slot screen diagnostics (`passive`/`no-pair`/`distinct`/`unresolved`) —
//!     crushing `Slot1TrapDAG(k=1..50)` (`2^{50}` slot-1 pieces in `< 1 ms`, `W_{H8} <= 2`),
//!     `70I1` Weapon 14 Breaker Class I (`w14_xover_se_dpn_3593`, `w14_xover_fifo_3611`) AND
//!     Class II (`w14_xover_se_dpn_2943`, `w14_xover_fifo_3321`), and `FixedGermJump(2^{30})`!
//!   - **Extended `src/potential_band.rs` (`70C1` + `70B1` + `70L1`)**:
//!     - `70C1` `O(1)` metadata-only `P0_R1` (`φ(a) == 0 || R_ub(w) <= 1`) free-end collapse (`0` mismatches, `0` `PotBandOK` violations),
//!     - `70B1` `d_max <= 1` `O(1)` `Ψ`-coboundary fast-path (`sign(b - a)`, `O(log(u+1))` counter per port, `100%` wire-for-wire `BF == NB` parity on `Ω(10,000+)`, `T_n T_m`, and random `d_max = 1` terms),
//!     - `70L1` `d_max <= 3` SKI constant-window `[1, 4]` verification (`R_live <= 4` across `SKIBC` titans, `0` violations, `SKIBC` `0`-`COMM` preservation vs `PureSKI`)!
//! - `v0.9.4` Upgrades (`69B6` + `69G1` + `70F1`):
//!   - **Highway #6 (`69B6`) `BandSLP` Multi-Band Lift-Grammar & Exact Free-Group Cancellation (`src/highway6.rs`)**:
//!     Zero-randomness, zero-hashing `ExactFGBandStore` (exact associative `top_node`, `z_node`, and
//!     nested `cost_node` monoids on `TurboDetLC` with deep-lift delegation) + general `R`-band
//!     `BandNode` (`s_lo >= 0, R >= 1`, `lift^s` normalization) + Open-Residual `BandForm`
//!     (`G = R_L ; C ; R_R` identically on all of `(0, ∞)` with all 5 free-group boundary-split rules)
//!     + unit-band & high-band (`R > 1`) canonical DAG-memoized orbit automata, crushing ALL `69B4`/`69B6`
//!     OpenBox & `STR = 7` champions (`OpenBox2Lam_v3_I(k=2..7)[se_dpn]` `W_h6 <= 6`, `canon_fgl == 8`;
//!     `OpenBox2Lam_v3_B(k=2..7)[se_dpn]` `W_h6 <= 16`; `OpenBox2Lam_v1(k=2..10)[outer]` `W_h6 <= 20`;
//!     `dpn_f9_v5` & `dpn_f9_v9` `W_h6 <= 12`; `dpn_f4_v7` `W_h6 <= 16`), symbolic `OpenBoxLiftTowerDAG(1..50)`
//!     (`2^{50}` lifted `R > 1` bands in `< 1 ms`!), and all 5 `v0.9.3` Highway #5 breakers (`0` regression)!
//!   - **`69G1` Universal Potential-Band Conservation Verifier & `O(1)` High-Ray Wire Shortcut (`src/potential_band.rs`)**:
//!     Exact port potential tracking `φ(p) ∈ {0, ..., d_max(t)}` across all `10` `BF` `OpNet` rules,
//!     live-verifying `Δ(w) == φ(b) - φ(a)` and `R_live(w) <= φ(a) + 1 <= d_max(t) + 1` (`0` violations
//!     across `100,000+` live port checks!) + `O(1)` high-ray shortcut (`x >= φ(a) + 1 => x + φ(b) - φ(a)`
//!     with zero wire-DAG traversal, bit-exact parity vs full `FusedDetLCRangeTable`!), plus `69G1`
//!     unrestricted `sqX(k) = X^{2^k}` contrast (`R_min = 2^k + 1`) and `W(k) = 5*W(k-2) + 1` verification!
//! - `v0.9.3` Upgrades (`69B4` + `68C2` + `69F1`):
//!   - **Highway #5 (`69B4`) `PieceSLP` Multi-Nonterminal Affine-Shift Grammar Solver (`src/highway5.rs`)**:
//!     Zero-randomness, zero-hashing exact Conjugate-Shift Support decomposition (`SlpNode` / `SlpStepDesc`)
//!     + `O(1)` signed/inverted nonterminals (`-X`) + single-shift `O(depth)` disjoint-support leaf
//!     routing + canonical DAG-memoized hierarchical block-transfer orbit automaton (`traverse_slp_nt`),
//!     crushing ALL 5 `69B1`/`69B4` Highway-#4 breakers (`TinyChurchMixed_v0(k8,s8)[LIFO]`,
//!     `BFLW_SignedComb_v1(k=2..8)[FIFO]`, `ThueMorseComb_BF(k=2..10)[FIFO]`, `SS_AltCasc(n=4..7)[FIFO]`,
//!     `FibComb_BF(k=3..12)[FIFO]` skipping `86,741+` steps!) AND `k = 1..50` symbolic multi-nonterminal
//!     `ThueMorseCombDAG`, `FibCombDAG`, and `SignedBflwCombDAG` (`> 10^{15}` bumps in `< 1 ms`)!
//!   - **`68C2` Unified `JumpPowDetLC` (`Pow` + 4-Way Heavy-Path Binary-Lifting Tables, `src/heavy_jump.rs` + `src/bits.rs`)**:
//!     Exact `JumpPowStore` with 2048-bit stack-allocated `JpLen`, `JpGate::{Leaf, Cat, Pow}`,
//!     `O(|D| log |D|)` 4-way tables (`|D|*(4*log2|D|+9)` entries), `jp_left_spine`, `jp_right_spine`,
//!     `jp_strip_trailing_ones`, `jp_pop_front(k <= 21)`, `jp_heavy_char_at`, `jp_heavy_split`,
//!     `O(1)` `jp_same_base_pow_lcp`, and unified `jp_top_down_lcp` (`PowExpTower(10)` `2^{1024}` bits
//!     in `<= 5` hops, `Fib(100) ++ 0 ++ 1^{2^{64}}` dropping `2^{64}` trailing ones in `<= 9` hops,
//!     `SameBasePow(2^{64}, 2^{64}-1)` LCP in `<= 3` steps) + `BitSlabStore` `O(1)` same-base `Rep` LCP!
//! - `v0.9.2` Upgrades (`68B2` + `68B3` + `68C1` + `68F2`):
//!   - **Highway #4 Symbolic `CombOrbitJump` & Zero-Ray Conjugate Normalization (`src/highway4.rs`)**:
//!     Zero-randomness, zero-hashing `ExactFGCanonStore` (with exact associative `z_aff` monoid on
//!     every `TurboDetLC` node) + `ShiftNormComb` (`ArithComb` `O(1)` + `CombTree` `O(k)`) +
//!     `ConjPowTower` + shift-equivariant period-`P` `CombOrbitJump`, collapsing `CascUTLC_BF(k=1..20)`
//!     (`2^{20} = 1,048,576` bumps!) from `W >= 2^k` to `W <= 13` in milliseconds with `0` mismatches,
//!     and solving symbolic `ZeroCombStepSLP(k=50)` (`2^{50}` bumps!) in `W = 3`!
//!   - **Sound Certified `FixesGeOne` Single-`L` Self-Loop Gauge Erasure (`Germs` §3 / `68B2`)**:
//!     Checked strictly on slots `>= 1` (never enters slot `0`!) in both `OpNet`/`S8Graph` (`BF`)
//!     and opt-in `V092Config::v092_sound_gauge_erasure()` (`IN4INHwMachine`, `+0B` POD bloat!),
//!     collapsing `CascUTLC_BF` `D_strahler^{1Q}: k -> 1` and `TinyChurchBF(k8)` `W: 394 -> 19` with
//!     bit-for-bit identical `PN` decisions against un-erased baseline (`0` mismatches!).
//!   - **Heavy-Path Binary-Lifting Boundary-Hop Accelerator (`src/heavy_jump.rs` + `src/bits.rs`)**:
//!     Exact zero-randomness `HeavyJumpDAG` (`left_jump`, `right_jump`, `last_zero_jump`, `heavy_jump`
//!     with 1024-bit `FlatLen` lengths) breaking `67C3`'s `H_pow = Omega(log M)` barrier to `O(log |D|)`
//!     on `Fibonacci(1000)` (`> 10^{208}`b), `ThueMorse(1000)` (`2^{1000}`b), `SharedFib_Core_UA_UB`,
//!     and `SharedTM_Core_UA_UB`, PLUS `O(log |D|)` binary-lifting `bit_take` & `bit_get_range64`
//!     acceleration in `BitSlabStore` (`+0B` on `L1BitSlot` / `L1BitAuxSlot`)!
//! - `v0.9.1` Upgrades (`66A` + `66B` + `66C` + `66D` + `66E` + `66F` + PR #9 §4 + `67F1`):
//!   - Ported `66C`'s **Zero-Allocation Top-Down Synchronized Stack-Machine `det_lc_lcp_top_down`**
//!     (`&self`, `0` store allocations per LCP call, `O(H · cvRounds B)`!), plus zero-alloc
//!     `cmp_lex_top_down` & `rope_char_at` (`O(H)`), shattering the `H^2` binary-search LCP wall
//!     across `2^4..2^{30}`-bit ropes, all 8 abstract separators, and `137` closed-UTLC titans
//!     (including `W = 41` `Cpl3(L^32(rk5 N4)_Sk, rk5 B3)` at `u = 35,000`)!
//!   - Added **PR #9 §4 Full Telemetry** (`Pr9Sec4Telemetry`) reporting BOTH coalescing-ON AND
//!     coalescing-OFF `(max_g |T_g^final|, max_g J_g, max_g M_g)` + argmax gates + top-level vs
//!     recursive query accounting (`∀ g: M_g = |T_g^final| + J_g`, `J_g = 0` when coalescing OFF,
//!     `+0B` POD bloat!).
//!   - Ported `66F` hot-path cleanups (`step_pair_inner` cold-only auxiliary rule outlining,
//!     `step_wavefront_l0` first-pair skip + small-batch register scan, batched `EraBuf` drains)
//!     AND added `+8` Sprint 66 verification tests (`110 / 110 PASS`): `66C` zero-alloc LCP,
//!     `66B` `SamePieceMergedDiamond` & `D_strahler^{1Q} <= 2`, `66A` `ctArgLoop` & `adv_deep_comm_B`,
//!     `66D` `inOut_has_lam` & `utHetProgComm16` (`COMM = 16`), `66E` `Asym_L8R4_zc4e1_zc7e5`
//!     (dormant-`e5`), `ZeroC_k5_d6_e3`, `NestL_k5_d6_e2` (`W = 1,645`), and PR #9 §4 conservation!
//! - `v0.9.0` Upgrades (`64B` + `64C` + `64D` + `64E` + `64F` + `65F`):
//!   - Back-ported `64F` CUDA `v12`'s strictly-LIFO direct-bit `ctx` + flat `br_pool` demand-walk
//!     + `1M`-DAG / `4M`-op `tower2` `RangeTable_DAG` sizing (**`70×` lower `uni_tower2` `peak_bits`:
//!     `107,964 -> 1,537`**, `-57.1M` L1 steps, `8,826,053` `RangeTable_DAG` hits, `W = 29`, `50/50`
//!     exact BLC parity, `BetaQuery = 0`, `0` leaks!), single-pass ST zero-atomic interning,
//!     `BasePtSlab`/`ZEntrySlab` ST fast paths, 256-bit Wavefront Bloom filter, `end_contract`
//!     no-socket fast-path, and exact `63B/63C` lazy-elided `RangeTable_DAG` conservation telemetry!
//!   - Ported `64C` **Incremental `IncF2Inv`** (`O(1)` `inc_f2_decide_eq` + `inc_f2_add_gate` /
//!     `inc_f2_append_comm_conj`, ZERO batch `reduce_f2_slp` re-scans!) + Balanced-BST `TurboDetLC`
//!     height & RAM accounting (`H_tree`, `H_loglen`, `rb_ram_ops`, `log2_store`) + ordered
//!     `GateIntervalTree` + `O(1)` `sq_info` squaring-tower table + `63B/63C` exact conservation
//!     across `130` closed-UTLC titans + `8` separators + `CascadingSplitDAG(1..8)` vs `.bfBridge`!
//!   - Full Sprint `64B`/`64D`/`64E` Verification Suite (`Cpl3(L^32(rk5 N4)_Sk, rk5 B3, 7,3)` `W=37`
//!     world record, `Cpl3(L^16(N4)_Sk, I, 5,2)` `ast=89`, `HO_CantSq(4,2)`, `CascadingSplitDAG(4)`
//!     vs `.bfBridge`, `utC2C3`/`utC3C3`/`utC2C2C2` nested multi-COMM `(H1)` vs `BF`, `evo_325`,
//!     `Asym_L6R4`/`R4L6_zc4e1_zc5e3` `62`-cell `e3` twins, `ZeroC_k5_d6_e1`/`e3`), `102/102 PASS`!
//! - `v0.8.9` Upgrades (`62B` + `62C` + `62D` + `62E` + `62F` + `63F`):
//!   - Ported `62F`'s lock-free `O(1)` dual `lift_peel` (`peel_pair_rw` + `is_strict_lift_rw` in
//!     `RankWordDAG`/`RangeTable_DAG`, plus `peel_l1_x0_lift1` & `lo >= 1` peeling in `Cut64`),
//!     `RangeTable`-before-`Cut64` hot-path ordering in `layer0.rs`, and `62F` tight inner-loop
//!     left-spine descent in `RangeTableDagEngine::eval_at`!
//!   - Executable safe-Rust `62C` Unified Shared-Arena `F_2` Lohrey + `DetLCBitDyadic` Engine
//!     (`SharedArenaDetLCStore`, `SharedLohreyDetLCF2Engine`, `SharedFusedDetLCRangeTable` with
//!     `Ray`/`ZeroRay`/`Cell` coalescing + `lift_peel` + `FixedGermJump` + `ScaleOrbitJump`,
//!     `SharedArenaOpNet`, `FusedCompDAGEvaluator` across ALL 8 abstract exponential separators +
//!     `--bench-shared-arena` across `85+` closed-UTLC titans, `0` randomness, `0` hashing, `0` `unsafe`)!
//!   - Full Sprint `62B`/`62D`/`62E` Verification Suite (`Cpl3way(L^16(N4)_Sk, B3)` `W_fused=20`,
//!     `ExpRocket(1..6)`, `TM_ExpRocket(1..4)`, `utD_DI` `low_dl0_at_A2` sub-interval cert,
//!     `utC2_D_KXI` `COMM=1` & `utC3_D_I` `COMM=2` `(H1)` vs `BF`, and `62`-cell exact twins
//!     `DblZeroC_k4e1_k5e1` & `DblZeroC_k5e1_k4e2`), `BetaQuery = 0`, `0` leaks!
//! - `v0.8.8` Upgrades (`60B` + `60C` + `60D` + `60E` + `60F` + `61F`):
//!   - Ported `60F`'s Sector-0-First `ljump`-Guarded Hybrid `rt_lookup` (`find_run_nxt_sector0`,
//!     `replace_left_run`, `match_cat_deep`, 1-entry `last_run_x` cache, out-of-line `mk_cat_alloc_slow`,
//!     single-load left-spine walks, and zero-`LOCK XCHG` single-thread ERA teardown)!
//!   - Executable safe-Rust `60C` `DetLCBitDyadic` Engine (`DetLCBitStore`, `DetLCBitPoint`,
//!     `DetLCBitPiece` with **adjacent-interval merging**, `DetLCBitPieceEvaluator`, `RleStackEvaluator`,
//!     all 6 Thompson-$F$ generators + power-run skips + `O(1)` `compare_to_one` + dual-mode `BF`/`NB`
//!     `DetLCBitOpNet` + `--bench-detlc-bit`, `0` randomness, `0` hashing, `0` `unsafe`)!
//!   - Full Sprint `60B`/`60D`/`60E` Verification Suite (`utP0Contract`, `utComm3Kret`,
//!     `HasOpNetContextTyping`, `Cpl_H7jK1_n{4..10}e1`, `Cpl_3way_L5R3_B3_N5`, `38`-cell Zero-Church
//!     coupled twins `Cpl_H7jK1_ZeroC4e1` & `Cpl_H7jK1_ZeroC4e2`), `BetaQuery = 0`, `0` leaks!
//! - `v0.8.7` Upgrades (`57C` + `58B` + `58C` + `58D` + `58F` + `59F`):
//!   - Ported `58F`'s Adaptive `Cut64` Depth-Gate (`depth > 44 && base_pt_idx < 2`) + `ROPE_ID`
//!     zero-stack-init fast-exit, Direct `zero_eval_memo` `O(1)` fast-path in `decide_pair_ord_rt` /
//!     `eval_at`, dedicated compact `rt_lookup_zero`, intra-bucket left-spine caching, and `O(1)` `CAT`
//!     `x_a == rec_p` fast-path in `RangeTable_DAG`!
//!   - Executable safe-Rust `57C`/`58C` Zero-Randomness, Zero-Hashing Lohrey `CompWP(F_2)` Engine
//!     (`DetLCF2Rope`, `LohreyDetLCF2Engine`, `detlc_f2_mul`, `reduce_f2_slp`, `lohrey_comp_wp_f2_equal`,
//!     `OnlineLohreyReflTracker` for live closed-UTLC `W = *_o C_2 ↪ F_2 ⋊_σ C_2`, plus `58C`
//!     `oa = ob => a_∞ = 0` audit across all suites)!
//!   - Full Sprint `58B`/`58D` Adversarial Crucible Suite (`SqC2_Cant(k, s)`, `CantThenSqBox`,
//!     `HO_CantSq(3, 1)`, `VerI_Sq`, `utEqExp_H2(3..5)`, `utEqExp_H2_comm3`, `T_EQ_TQBF`, `utM1`,
//!     `ReadPN(True/False)`) verified with exact parity, `BetaQuery = 0`, `0` leaks!
//! - `v0.8.6` Upgrades (`56A` + `56B` + `56C` + `56D` + `56F` + `57F`):
//!   - Upgraded `src/det_lc.rs` to `56C`'s Full Multi-Level Iterative Cole-Vishkin `DetLC` Grammar
//!     (`multi_det_lc_root_id`, `multi_det_lc_concat`, `multi_det_lc_split`, `multi_det_lc_lcp`,
//!     strict `<= floor(log2 |s|) + 1` contraction levels, exact canonical root across arbitrarily
//!     misaligned `CatTree`s, `O(log M)` boundary-reparse, `0` randomness, `0` hashing)!
//!   - `56F`-inspired zero-atomic `era_release_rope_one` fast-skip (eliminating 3 `LOCK XCHG`s on
//!     every zero-`BitSlp` rope free), Zero-IO 4T Fast Prologue in `run_mt_scoped` (eliminating
//!     idle-worker spin contention on zero-IO `RangeTable_DAG` workloads such as `SqAltF0F1(5)` 4T
//!     and `Comm4_Sq(2)` 4T), and single-pass left-spine zero-copy `RangeTable_DAG` + `RtHead` tuning!
//!   - Full Sprint 56 Monster & Witness Suite (`SharedNestCant_UA_k1..k10`, `SharedNestSq_UA_k1..k10`,
//!     `T_DUAL_TQBF`, `utG_hybrid`, `utG_mini`, `ctT2`, `ctArgLoop`) with 3-way exact oracle parity!
//! - `v0.8.5` Upgrades (`54A` + `54C` + `55F`):
//!   - Machine-proved (`54A` `theorem_opnet_dupAnn_same_origin`, Lean 4.24.0, 0 `sorry`) UNCONDITIONAL
//!     `O(1)` `origin_a != origin_b => COMM` fast-reject (`orig_fast_comm`) executing in 1 CPU cycle
//!     with ZERO Layer-1 dispatch, ZERO `RangeTable_DAG` lookup, and ZERO `BitSlp` allocation,
//!     audited against exact 3-way `BitSlp` oracle (`0` mismatches)!
//!   - Zero-randomness, zero-hashing `54C` `TurboDetLC` 4-round Cole-Vishkin 6-coloring (`L=1, R=5`)
//!     local-minima canonical signature tree (`src/det_lc.rs`, `FlatLen` 1024-bit lengths) crushing
//!     misaligned Sturmian `FibWord(200)` `lcp(F_n, F_{n-2}·F_{n-1})` by `> 400x` in safe Rust!
//!   - 8-byte packed `RtHead` (`epoch:16 | head:24 | sym_mask:24`, cutting `rt_heads` RAM 50%),
//!     zero-`LOCK XCHG` `BitSlabStore::era_release_one` fast-path for `left_depth < 2` bit nodes,
//!     and `RW_FLAG_TOP_{POS,NEG}_AT1` zero-load affine pre-filters (`RwNode == 16B`).
//! - `v0.8.4` Upgrades (`52C` + `52F` + `53F`):
//!   - Persistent Power-of-2 Left-Spine Binary-Lifting `JumpRope` in `BitSlabStore` (`O(log |D|)`
//!     hops completely independent of unfolded length `M`: `7` hops on `FibWord(1000)` of length
//!     `7.033 × 10^{208}` bits vs `998` naive left-spine steps — `142.6×` fewer hops!) +
//!     lazy 32B `DagJumpNode` binary-lifting acceleration on deep `RangeTable_DAG` ropes (`H >= 8`)!
//!   - Sprint 52F 8B Zero-Load Fast-Reject `RtRecSlot` (`32B` half-cache-line aligned: `p_len32` +
//!     `p_fc_kind`) + 64B cache-aligned hot-chunk `DagRopeNode` + zero-load `RwNode` affine
//!     pre-filter bits + zero-load `has_canon_unions` guard + single-pass root `eval_at` miss!
//! - `v0.8.3` Upgrades (`50C` + `51F`): Proved-sound Compressed `RangeTable_DAG`
//!   (`(p_rope_id, [lo, hi], q_rope_id)` over 64B cache-line persistent AVL RLE-normal `DagRope`
//!   with exact 118-bit lengths, 61-bit Mersenne rolling hash fast-reject, deterministic
//!   zero-collision `slice_eq`, `i64` `top_aff`/`z_aff` shifts up to `±10^{18}`, and `O(1)` epoch
//!   soft-clear eliminating rope-cap saturation cliffs)!
//! - `v0.8.2` Upgrades (`48C` + `49F`): Proved-sound `GramCut_Q` `O(1)` invertible affine shifts
//!   (`top_aff` on `top_sym == max_idx(w)` and `z_aff` on leading `0`-runs), run-length-factored
//!   inline `CutState` (`g <= 8`, `S1`/`SR`) + Exact Barrier Decomposition, and zero-POD L0 flag-gated
//!   `RankWord` tracking (`L0_FLAG_RW_NON_ID` / `L0_FLAG_BK_RW_NON_ID`)!
//! - `v0.8.1` Upgrades (`47C` + `47F`): Proved-sound conservative `max_ts + 1` `RankWordDAG` +
//!   exact barrier-decomposed `GramRope` + stackless register-only `Cut64` + zero-`WaitPair` inline!
//! - `v0.8.0` Upgrades (`Germs` Beta-Free `[w]X` + `FreeRack` `L1A` Origin & `SL_2(F_65521)` + `Cut64` `L1B`)
//! - `v0.7.0`..`v0.4.0` Breakthroughs (`CtlBetaThreshTable`, `CtlRevBasePtTable`, `CtlLocalIdForwardTable`,
//!   `DyadInt`/`BBox`, `sh_∞`, `CtlCoreJetTable`, `lead0` zero-byte packing, Myers `LeftSpineJump`,
//!   `CtlOrbitTable`, `CtlCancelTable`, `BasePtSlot`, Wavefront/Multi-Core/DemandWalk, `>10^{182}`b `BigLimb`).

pub mod benchmarks;
pub mod bigint;
pub mod bits;
pub mod det_lc;
pub mod fast_layer0;
pub mod heavy_jump;
pub mod highway4;
pub mod highway5;
pub mod highway6;
pub mod highway8;
pub mod highway10;
pub mod layer0;
pub mod layer1;
pub mod potential_band;
pub mod rangetable_dag;
pub mod rank_gramcut;
pub mod slab;
pub mod term;

/// Compile-time and runtime struct size summary for GPU/ASIC hardware layout verification.
#[derive(Copy, Clone, Debug)]
pub struct StructSizeAudit {
    pub fast_l0_cell: usize,
    pub l0_slot: usize,
    pub l0_bk_slot: usize,
    pub l1_rope_slot: usize,
    pub l1_bit_slot: usize,
    pub l1_bit_aux_slot: usize,
    pub big_limb_slot: usize,
    pub z_entry_slot: usize,
    pub base_pt_slot: usize,
    pub io_msg: usize,
}

pub const fn struct_size_audit() -> StructSizeAudit {
    StructSizeAudit {
        fast_l0_cell: core::mem::size_of::<fast_layer0::Layer0Cell>(),
        l0_slot: core::mem::size_of::<layer0::L0Slot>(),
        l0_bk_slot: core::mem::size_of::<layer0::L0BkSlot>(),
        l1_rope_slot: core::mem::size_of::<layer1::L1RopeSlot>(),
        l1_bit_slot: core::mem::size_of::<bits::L1BitSlot>(),
        l1_bit_aux_slot: core::mem::size_of::<bits::L1BitAuxSlot>(),
        big_limb_slot: core::mem::size_of::<bigint::BigLimbSlot>(),
        z_entry_slot: core::mem::size_of::<layer1::ZEntrySlot>(),
        base_pt_slot: core::mem::size_of::<layer1::BasePtSlot>(),
        io_msg: core::mem::size_of::<slab::IOMsg>(),
    }
}

// Compile-time hardware alignment / width guarantees!
const _: () = {
    assert!(core::mem::size_of::<fast_layer0::Layer0Cell>() == 32);
    assert!(core::mem::size_of::<layer0::L0Slot>() == 32);
    assert!(core::mem::size_of::<layer0::L0BkSlot>() == 32);
    assert!(core::mem::size_of::<layer1::L1RopeSlot>() == 64);
    assert!(core::mem::size_of::<bits::L1BitSlot>() == 64);
    assert!(core::mem::size_of::<bits::L1BitAuxSlot>() == 64);
    assert!(core::mem::size_of::<bigint::BigLimbSlot>() == 64);
    assert!(core::mem::size_of::<layer1::ZEntrySlot>() == 32);
    assert!(core::mem::size_of::<layer1::BasePtSlot>() == 8);
    assert!(core::mem::size_of::<slab::IOMsg>() == 32);
};
