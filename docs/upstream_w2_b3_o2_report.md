# Track 27D — Model W2 `RAMPotentialW2`, Unbounded-Handle `CandW2Impl` (`B1/B2/B5-W2`), `B3` Manager-Erasure Advance, and `O2/O3` Vacuous Root `LAM × DUP-` Coverage

**Track**: 27D (Math Assault #4: Upstream `s8s10-bookkeeping` `RAMPotentialW2` (`Nat → Nat → Nat`) & `O1–O4` / `B3` Pairing-Faithfulness Advance — Candidate 101 / `s8s10-cdd101`, Sprint 27)  
**Deliverables**:
- [`UpstreamW2AndB3Advance.lean`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/04_upstream_o1_o4_and_b3/UpstreamW2AndB3Advance.lean) (`4,440` lines, `246,574` bytes; `175` theorems [`85` public], `77` definitions/abbrevs, `4` structures, `2` inductives; directly imports live upstream `S8S10.RAMPotentialCertificate` and `S8S10.NativeNoRootLambdaCopyCoverage`)
- [`UpstreamW2AndB3Advance.olean`](file:///d:/Documents/Google%20Gemini/Bookkeeping%20Research/sprint_27/04_upstream_o1_o4_and_b3/UpstreamW2AndB3Advance.olean) (`17,197,920` bytes; compiled in `31s` via Lean `4.24.0` against read-only upstream `s8s10-bookkeeping` `.olean`s)

**Epistemic Tag Legend**:
- **`[机证]`**: Machine-checked in Lean `4.24.0` directly against live upstream `S8S10.*` `.olean`s with **0 errors, 0 warnings, 0 stdout bytes, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`**.
- **`[开放]`**: Open mathematical / formalization obligation explicitly isolated as a typed Lean hypothesis (`Prop` / `structure`) rather than postulated as an axiom.

---

## 1. Live Compilation, Hygiene & Axiom Audit `[机证]`

### 1.1 Exact Reproducible Build Command
```powershell
$env:LEAN_PATH = "d:\Documents\Google Gemini\Bookkeeping Research\s8s10-bookkeeping\.lake\build\lib\lean;d:\Documents\Google Gemini\Bookkeeping Research\s8s10-bookkeeping\.lake\packages\lamping\.lake\build\lib\lean"
& "C:\Users\ASUS\.elan\toolchains\leanprover--lean4---v4.24.0\bin\lean.exe" `
  -o "d:\Documents\Google Gemini\Bookkeeping Research\sprint_27\04_upstream_o1_o4_and_b3\UpstreamW2AndB3Advance.olean" `
  "d:\Documents\Google Gemini\Bookkeeping Research\sprint_27\04_upstream_o1_o4_and_b3\UpstreamW2AndB3Advance.lean"
```
> **Note on `LEAN_PATH`**: `S8S10.RAMPotentialCertificate` sits in the lightweight `S8S10.Foundation` closure (requiring only `s8s10-bookkeeping\.lake\build\lib\lean`), while `S8S10.NativeNoRootLambdaCopyCoverage` transitively imports `Lamping.*` from the read-only Lake dependency `s8s10-bookkeeping\.lake\packages\lamping\.lake\build\lib\lean`. Both paths are strictly read-only.

- **Exit code**: `0` (`31s`)
- **Stdout / stderr**: `0` bytes (`0` errors, `0` warnings)
- **Hygiene scan (`sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `admit`)**: `0` matches
- **Read-only repository integrity**: `git status --short` on both `s8s10-bookkeeping/` and `s8s10-cdd101/` is completely empty.

### 1.2 Live `#print axioms` Audit `[机证]`
Verified by importing the compiled `UpstreamW2AndB3Advance.olean` alongside upstream `.olean`s (`35` public declarations audited):

| Declaration Group | Target | Axioms Used |
|---|---|---|
| `RAMPotentialW2.Certificate.{ofUpstream, noInfiniteSilent, peakWidthW2, logWidthRAM}`, `candW2Impl`, `candW2_enabledTotal`, `edgeDecoration_active_core_reflects`, `candW2_initial_related` | `W2`, `B1`, `B3` | `[propext, Quot.sound]` |
| `manager_chain_has_active_pair`, `candW2Rule_nonFan_exact` | `B3` | `[propext]` |
| `compileRoot_id_lt_length`, `RAMPotentialW2.Certificate.{nearLinearRAM, polyRAM_of_nearLinear, polyRAM_of_polyRate}`, `candW2_prefixCert`, `candW2_silent_steps_8u/14u`, `candW2_weights_4_6_21_unique_min`, `candW2Record_unbounded`, `candW2Mgr_unbounded`, `candW2_trace_maxHandle_le`, `candW2_ramW2Cert`, `candW2_logWidthRAM`, `candW2_nearLinearRAM` | `W2`, `B2`, `B5-W2` | `[propext, Classical.choice, Quot.sound]` |
| `edgeDecoration_readsDecorated_iff`, `candW2_observe`, `candW2_finish`, `buildCandW2Refinement`, `candW2_end_to_end_w2_spec` | `B3` | `[propext, Classical.choice, Quot.sound]` |
| `vacuous_lambdaCopy_at_fuel`, `step_vacuous_lambdaCopy`, `finite_prefix_ext`, `halt_ext`, `contract_iff_vacuous_sharpening`, `vacuous_root_lambdaCopy_strict_extension` | `O2/O3` | `[propext, Classical.choice, Quot.sound]` |

Zero custom axioms, zero `Lean.ofReduceBool` / `native_decide` axioms (all finite skeleton/witness checks run inside the Lean kernel via `decide` / `decide +kernel`).

---

## 2. Executive Summary of Closed Gaps & Advances

| Target | Upstream / Sprint 26H Gap | Sprint 27D Formalization in `UpstreamW2AndB3Advance.lean` | Status |
|---|---|---|---|
| **Part 0** | Needed presentation-invariant max-handle lifting & compiler node-ID bound | `netMaxVal` / `graphMaxVal` / `liveMaxVal`, `netMaxVal_contract_le`, `compileRoot_id_lt_length` (`∀ p ∈ (compileRoot A t).nodes, p.1 < nodes.length`) | **`[机证]`** |
| **Target 1A (`RAMPotentialW2`)** | Upstream `RAMPotential.Certificate.widthBound : Nat → Nat` blocked `Θ(log(n+u))` Model W2 certificates | `S8S10.RAMPotentialW2`: `w2WidthBound c_w n u := c_w * (Nat.log2 (2 + n + u) + 1)`, `PeakWidthBoundW2`, `LogWidthRAM`, horizon-parameterized 4-component `PotentialComponentsW2`, `RAMPotentialW2.Certificate` (`widthBound : Nat → Nat → Nat`), `Certificate.ofUpstream` (strictly extending upstream), `noInfiniteSilent`, `prefixWork`, `peakWidthW2`, `logWidthRAM`, live upstream `NearLinearRAM`, `PolyRAM` (`polyRAM_of_nearLinear` & `polyRAM_of_polyRate`), and `CostBound` | **`[机证]`** |
| **Target 1B (`CandW2Impl`: `B1`, `B2`, `B5-W2`)** | Sprint 26H `cand101Impl` used 6-bit truncated finite-state payloads (`< 128` states) | Genuine **UNBOUNDED-HANDLE** `CandW2Record` (`scopeHandle`, `acc0Handle`, `acc1Handle : Nat`) & `CandW2Mgr` (`afL`, `afR`, `afE` with `Nat` handles), self-delimiting prefix-free injective `BitEncoding`s (`candW2RecordEnc`, `candW2MgrEnc`), formal anti-truncation proofs (`candW2Record_unbounded`, `candW2Mgr_unbounded`), live `B1` (`candW2Impl`, `candW2_enabledTotal`), live `B2` (`(4, 6, 21)`, `T_silent ≤ 8u ≤ 14u`, unique minimality), live handle-growth invariant (`candW2_trace_maxHandle_le`: `≤ n + u`), and live `B5-W2` (`candW2_ramW2Cert` with 4-component `(4,6)+(44,66)+(40,60)+(28,42) = 29·(4,6)`, `w2WidthBound 14`, `polylogStepRate 609 1`, yielding unconditional `LogWidthRAM` and live upstream `NearLinearRAM` (`c = 1`) + `PolyRAM` (`k = 2`)) | **`[机证]`** |
| **Target 2 (`B3` Refinement Advance)** | Sprint 26H discharged only `3/10` fields of `S8S10.Refinement`, leaving `7/10` abstract | Pushed from `3/10` to **`8/10` fields directly discharged / concretely constructed** for unbounded-handle `candW2Impl`: `enabled`, `wiring`, `diamond`, concrete `CandW2Related`, concrete `CandW2Corresponds`, unconditional `initial` (`candW2_initial_related`), unconditional `observe` (`candW2_observe` via universal manager-bypassing `followManagers` + `edgeDecoration_readsDecorated_iff` generalizing upstream `CoreObservation.lean` from `M = Empty` to arbitrary `M`!), and `finish` (`candW2_finish` via `B2` silent drop `≥ 2` + `edgeDecoration_active_core_reflects`)! Also proved `manager_chain_has_active_pair` (chain-orientation pigeonhole) and `candW2Rule_nonFan_exact` (all 24 non-fan commit pairs match `RefFire o` unconditionally). Isolated the exact remaining structural transport (`CandW2ErasureTransport`) and single scalar equation (`CandW2FanOracleFaithful`) | **8/10 `[机证]`**, **2/10 factored (`[开放]`)** |
| **Target 3 (`O2/O3` `hasRootLambdaCopy` Advance)** | Upstream `NativeNoRootLambdaCopyCoverage.contract_iff` left ALL `hasRootLambdaCopy` traces open | Proved `vacuous_lambdaCopy_at_fuel` and `step_vacuous_lambdaCopy`: ANY root-component vacuous `LAM × DUP-` (binder port `(.port p 1)` wired to `.eraNeg`, i.e., duplicating `λ_. M`) preserves `DemandTransparentRead.ReadsRoot` **at the exact same fuel** across arbitrary sharing, nesting, and β-steps! Proved `finite_prefix_ext`, `halt_ext`, `reads_join_ext`, `halts_agree_ext`, drop-in strict sharpening `contract_iff_vacuous_sharpening` (replacing `hasRootLambdaCopy` with `hasNonVacuousRootLambdaCopy` in both `O2` and `O3`), and concrete strict-extension witness `vacuous_root_lambdaCopy_strict_extension` on `(λf. f f) (λ_. λx. x)` (`hasRootLambdaCopy = true` yet `noNonVacuousRootLambdaCopy = true`) | **`[机证]`** |

---

## 3. Key Technical Innovations `[机证]`

1. **Horizon-Parameterized 4-Component Model W2 Potential (`RAMPotentialW2.Certificate`)**:
   - Naively multiplying a graph potential `P(g)` by a dynamic `L(g) = Nat.log2 (2 + maxHandle(g)) + 1` suffers `Θ(u)` potential jumps at power-of-2 boundaries `2^k - 1 → 2^k` when `P(g) = Θ(u)`.
   - Fixing the trace commit horizon `U` before telescoping (so `L(n, U) = Nat.log2 (2 + n + U) + 1` stays constant across every step of a prefix with `≤ U` commits) eliminates boundary jumps completely while preserving:
     - **Unconditional administrative-livelock exclusion** (`noInfiniteSilent`, setting `U := commits(pre)` since silent suffixes add `0` commits),
     - **Exact 4-component decomposition** (`(4, 6) + (44, 66) + (40, 60) + (28, 42) = 29 · (4, 6) = (116, 174)`, multiplied by `L(n, U)`),
     - **Sharp Model W2 bit-width invariant** `hc.maxTouchBits ≤ 14 · (Nat.log2 (2 + n + u) + 1)` backed by self-delimiting prefix-free `BitEncoding`s and our proved handle-growth invariant `liveMaxVal cellMaxHandle g ≤ n + u`,
     - **Direct discharge of LIVE upstream `S8S10.RAMPotential.NearLinearRAM` (`c = 1`, `C = 609`) and `PolyRAM` (`k = 2`)**.

2. **Universal Manager-Bypassing Readback (`followManagers`) & Arbitrary-`M` `CoreObservation` Generalization**:
   - Upstream `S8S10/CoreObservation.lean` proved `readsDecorated ↔ ReadsRoot` only for `M = Empty`.
   - Defining presentation-invariant manager-bypassing traversal `followManagers : Net (Cell R M) → Nat → Endpoint → Option Endpoint` and proving `edgeDecoration_followManagers_iff` by induction on `EdgeDecoration` discharges **`edgeDecoration_readsDecorated_iff`** for **ARBITRARY manager types `M`**, immediately discharging `observe` (`readsDecorated ↔ bareReferenceObservation`) and `edgeDecoration_active_core_reflects` (which, combined with `B2`'s `≥ 2` silent drop in `candW2_live_sharp_step`, discharges `finish`).

3. **Sharp Maximal Boundary of `DemandTransparentRead` on `LAM × DUP-` (`VacuousLambdaCopyCoverage`)**:
   - In `LAM × DUP-` (`FanNativeWires.wire_iff`), the body front is `.dupNeg` (transparent to `DemandTransparentRead`), while the binder front is `.dupPos` (`.stuck` in `DemandTransparentRead`).
   - Whenever the copied lambda's binder port `(.port p 1)` is wired to `.eraNeg` (`isVacuousLambdaCopy f = true`), readback can never enter `(.port p 1)` from `.pin 0` (`notEra : e ≠ .port eraId 0` is invariant across all syntax children), while lexical binder stacks satisfy `EnvRel g.nextId p env₁ env₂` (`∀ m ≠ p, m < g.nextId → env₁.idxOf? m = env₂.idxOf? m`).
   - This gives a clean, zero-extra-fuel preservation proof and a drop-in strict sharpening of upstream `NativeNoRootLambdaCopyCoverage.contract_iff`, verified on the explicit closed non-affine witness `(λf. f f) (λ_. λx. x)`.

---

## 4. Brutal Epistemic Honesty: Exact Remaining `[开放]` Obligations

1. **Remaining `B3` Obligations (`[开放]`)**:
   - **`CandW2FanOracleFaithful o`** (the core mathematical heart of `B3`): proving that a concrete Pure-$F^+$ / `LSRope` local pairing rule (`candW2PairingBit rA rB`) agrees with the upstream `StableBindings` oracle `o r i j` on every reachable `dupPos >< dupNeg` meeting. Note that `candW2Impl` here uses a lightweight monotone handle update (`max + 1`) sufficient for the exact Model W2 bit-width and RAM-potential architecture; full semantic faithfulness requires coupling to Candidate 101's full `LSRope`/Pure-$F^+$ rewrite algebra (not just scalar `max + 1`).
   - **`CandW2ErasureTransport o`** (mechanical `ContractWire` plumbing): proving that `contract` on S1–S6 and C1–C26 preserves the inductive `EdgeDecoration` witness (`silentPreserves`, `commitSimulates`, and `replayStep` chaining our proved `manager_chain_has_active_pair` with `candW2_prefixCert` silent termination). Note that `candW2Rule_nonFan_exact` already discharges all 24 non-fan commit pairs' action/RHS equality unconditionally.
2. **Remaining Upstream `O1–O4` Obligations (`[开放]` inside `s8s10-bookkeeping`)**:
   - **`O1`**: Universal `LampingReportAgreement.StableBindings` across all closed UTLC inputs.
   - **`O2`/`O3` (strictly narrowed!)**: Now restricted strictly to traces with `hasNonVacuousRootLambdaCopy fs = true` — i.e., root-component `LAM × DUP-` where the copied lambda actually uses its bound variable (not wired to `.eraNeg`), where the new `.dupPos` binder front genuinely requires Lamping's scope-keyed `ScopedReferenceReading` rather than stateless `DemandTransparentRead`.
   - **`O4`**: Universal inverse standard-β frontier closure (`frontier u → frontier t`) on non-affine, non-`LampingCommCriterion.Covered` closed UTLC terms.
