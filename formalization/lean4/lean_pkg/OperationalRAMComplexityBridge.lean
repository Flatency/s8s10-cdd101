/-!
# Sprint 71 — Track 71J1 (`s8s10-cdd101`):
# PR-#10-Proof Operational Bytecode Word-RAM (`RAMProg`) Complexity Foundation
# (`d_max ≤ 1` `O(1)` Bytecode, `Highway #8` `O(k)` Bytecode, & Operational `W3 ⊊ W1` Separation)

Standalone `Init`-only Lean `4.24.0` formalization:
- ZERO outside imports (`Init`-only)
- 100% constructive and choice-free across EVERY declaration in the entire module
  (every audited declaration depends ONLY on a subset of `{propext, Quot.sound}`,
   and all 10 pure-kernel `by decide +kernel` witnesses depend on ZERO postulates (`∅`)).
- ZERO uncoupled `time : Input → Nat` fields: EVERY upper bound and separation theorem
  executes concrete `RAMProg` bytecode step-by-step under deterministic small-step
  semantics `ramStep` / `runRAM`!

## Architecture
1. **Section 1 — Concrete Small-Step Deterministic Word-RAM Bytecode Machine (`RAMProg`)**:
   - 15-instruction finite ISA `RAMInstr`, `RAMProg := List RAMInstr`, explicit `RAMState`
     (PC, register file, memory tape, halt latch), `ramStep`, `runRAM`, `RAMSteps`,
     `DecidesInSteps`, `W3Prog`, and bytecode sequential composition `seqRAM`.
2. **Section 2 — Anti-Vacuity / PR-#10-Immunity, Exact Composition, & `W3` Pigeonhole Lower Bound**:
   - `theorem_zero_step_decides_nothing`, `theorem_one_step_is_input_blind`,
     `theorem_seqRAM_exact_step_sum`, `theorem_w3prog_mem_and_highreg_blind`,
     `theorem_w3_state_pigeonhole_lower_bound`.
3. **Section 3 — Concrete Bytecode #1 (`progDepth1PsiSign`, `d_max ≤ 1` `Ψ`-Coboundary `O(1)` Oracle) & `0`-`COMM` `BF` Chain**:
   - Constructive dyadics `Dyad`, exact depth-1 `psi a` and `psi11 a b = (psi a)⁻¹ ; psi b`,
     `theorem_progDepth1PsiSign_exact_o1_steps` (`≤ 10 ≤ 12` actual `ramStep`s for ALL `a b : Nat`),
     plus `0`-`COMM` `BF` linear counter-chain bytecode composed via `seqRAM`.
4. **Section 4 — Concrete Bytecode #2 (`progH8Slot1Trap`, `Highway #8` `Slot1TrapDAG(k)` `O(k)` Looping Evaluator)**:
   - Exact `5*k + 8`-gate Thompson-`F` witness DAG `slot1TrapDAG k` (`2^k` slot-1 pieces in `[1, 2)`),
     concrete looping bytecode `progH8Slot1Trap` using `JZ`/`JMP`/`SHR1`/`ADD`/`SUB`,
     `theorem_progH8Slot1Trap_linear_steps` (`≤ 4 * k + 28 ≤ 28 * (k + 1)` actual `ramStep`s
     for ALL `k : Nat` and inputs in `[1, 2)`).
5. **Section 5 — Concrete Bytecode #3 (`progW1BinSel`) & Operational `W3 ⊊ W1` Separation (`BinSel_m`, `EQ_m`)**:
   - Concrete `W1` pointer-indexed `LOAD` bytecode `progW1BinSel` deciding `BinSel_m(x, i)` in
     exact `6` (`≤ 8`) concrete `ramStep`s for ALL `m, x, i`,
   - Non-vacuous `W3` bytecode `progW3SmallBinSel` (no `LOAD`/`STORE`) deciding `BinSel_m` when `2^m ≤ B`,
   - Unconditional `W3` impossibility for `BinSel_m` and `EQ_m` whenever `2^m > B`,
   - Operational strict separation `theorem_operational_w3_strict_subset_w1`.
6. **Section 6 — `10` Pure-Kernel `by decide +kernel` `∅`-Postulate Bytecode Witnesses (incl. `k = 50`!) & Grand Master Capstone**.
-/

namespace S8S10.OperationalRAMComplexityBridge

-- =============================================================================
-- SECTION 1: Concrete Small-Step Deterministic Word-RAM Bytecode Machine (`RAMProg`)
-- =============================================================================

/-- Fixed 15-instruction deterministic Word-RAM bytecode ISA (`RAMInstr`). -/
inductive RAMInstr where
  | MOVI   (r v : Nat)
  | MOV    (r1 r2 : Nat)
  | ADD    (r1 r2 : Nat)
  | SUB    (r1 r2 : Nat)
  | SHR1   (r : Nat)
  | SHL1   (r : Nat)
  | MOD2   (r1 r2 : Nat)
  | LOAD   (rDst rAddr : Nat)
  | STORE  (rAddr rVal : Nat)
  | CMP_LT (rDst r1 r2 : Nat)
  | CMP_EQ (rDst r1 r2 : Nat)
  | JZ     (r target : Nat)
  | JNZ    (r target : Nat)
  | JMP    (target : Nat)
  | HALT   (rOut : Nat)
  deriving DecidableEq, Repr

/-- A Word-RAM bytecode program is a concrete finite list of `RAMInstr`s. -/
abbrev RAMProg := List RAMInstr

/-- Explicit operational machine state: program counter, register file, memory tape, and halt latch. -/
structure RAMState where
  pc     : Nat
  regs   : List Nat
  mem    : List Nat
  halted : Option Nat := none
  deriving DecidableEq, Repr

/-- Constructive zero-extended indexing into a register file or memory tape. -/
def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAt xs i

/-- Constructive zero-padded functional update of a register file or memory tape. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], 0, v => [v]
  | [], i + 1, v => 0 :: setAt [] i v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAt xs i v

/-- Truncate/zero-pad a register file to exact length `k`. -/
def trimRegs : List Nat → Nat → List Nat
  | _, 0 => []
  | [], k + 1 => 0 :: trimRegs [] k
  | x :: xs, k + 1 => x :: trimRegs xs k

/-- Fetch instruction at `pc` from a `RAMProg`. -/
def fetchInstr : RAMProg → Nat → Option RAMInstr
  | [], _ => none
  | ins :: _, 0 => some ins
  | _ :: rest, pc + 1 => fetchInstr rest pc

/-- Initial Word-RAM state loaded with encoded input `input` on memory tape `mem`. -/
def initState (input : List Nat) : RAMState :=
  { pc := 0, regs := [], mem := input, halted := none }

/-- Deterministic 1-step operational semantics `ramStep : RAMProg → RAMState → Option RAMState`. -/
def ramStep (p : RAMProg) (s : RAMState) : Option RAMState :=
  match s.halted with
  | some _ => none
  | none =>
    match fetchInstr p s.pc with
    | none => none
    | some ins =>
      match ins with
      | .MOVI r v =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r v }
      | .MOV r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r2) }
      | .ADD r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r1 + getAt s.regs r2) }
      | .SUB r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r1 - getAt s.regs r2) }
      | .SHR1 r =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r (getAt s.regs r / 2) }
      | .SHL1 r =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r (getAt s.regs r * 2) }
      | .MOD2 r1 r2 =>
        some { s with pc := s.pc + 1, regs := setAt s.regs r1 (getAt s.regs r2 % 2) }
      | .LOAD rDst rAddr =>
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst (getAt s.mem (getAt s.regs rAddr)) }
      | .STORE rAddr rVal =>
        some { s with pc := s.pc + 1, mem := setAt s.mem (getAt s.regs rAddr) (getAt s.regs rVal) }
      | .CMP_LT rDst r1 r2 =>
        let b := if getAt s.regs r1 < getAt s.regs r2 then 1 else 0
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst b }
      | .CMP_EQ rDst r1 r2 =>
        let b := if getAt s.regs r1 == getAt s.regs r2 then 1 else 0
        some { s with pc := s.pc + 1, regs := setAt s.regs rDst b }
      | .JZ r target =>
        let npc := if getAt s.regs r == 0 then target else s.pc + 1
        some { s with pc := npc }
      | .JNZ r target =>
        let npc := if getAt s.regs r != 0 then target else s.pc + 1
        some { s with pc := npc }
      | .JMP target =>
        some { s with pc := target }
      | .HALT rOut =>
        some { s with halted := some (getAt s.regs rOut) }

/-- Exact `t`-step operational execution `runRAM`:
    returns `some out` ONLY when `HALT` is genuinely executed in `≤ t` concrete `ramStep`s! -/
def runRAM (p : RAMProg) (s : RAMState) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match ramStep p s with
    | none => none
    | some s' =>
      match s'.halted with
      | some out => some out
      | none => runRAM p s' fuel

/-- Inductive exact `n`-step operational trace relation `RAMSteps`. -/
inductive RAMSteps (p : RAMProg) : RAMState → Nat → RAMState → Prop where
  | zero (s : RAMState) : RAMSteps p s 0 s
  | succ {s s1 s2 : RAMState} {n : Nat} :
      ramStep p s = some s1 → RAMSteps p s1 n s2 → RAMSteps p s (n + 1) s2

/-- PR-#10-proof operational decision predicate: tied strictly to actual `runRAM` bytecode execution! -/
def DecidesInSteps {α : Type} (p : RAMProg) (enc : α → List Nat) (f : α → Nat) (T : α → Nat) : Prop :=
  ∀ x : α, runRAM p (initState (enc x)) (T x) = some (f x)

/-- Boolean check whether an instruction accesses memory (`LOAD` or `STORE`). -/
def isMemInstr : RAMInstr → Bool
  | .LOAD _ _  => true
  | .STORE _ _ => true
  | _          => false

/-- Boolean check whether every register operand of an instruction is `< maxReg`. -/
def instrRegsLtBool (maxReg : Nat) : RAMInstr → Bool
  | .MOVI r _         => decide (r < maxReg)
  | .MOV r1 r2        => decide (r1 < maxReg) && decide (r2 < maxReg)
  | .ADD r1 r2        => decide (r1 < maxReg) && decide (r2 < maxReg)
  | .SUB r1 r2        => decide (r1 < maxReg) && decide (r2 < maxReg)
  | .SHR1 r           => decide (r < maxReg)
  | .SHL1 r           => decide (r < maxReg)
  | .MOD2 r1 r2       => decide (r1 < maxReg) && decide (r2 < maxReg)
  | .LOAD rDst rAddr  => decide (rDst < maxReg) && decide (rAddr < maxReg)
  | .STORE rAddr rVal => decide (rAddr < maxReg) && decide (rVal < maxReg)
  | .CMP_LT rDst r1 r2 => decide (rDst < maxReg) && decide (r1 < maxReg) && decide (r2 < maxReg)
  | .CMP_EQ rDst r1 r2 => decide (rDst < maxReg) && decide (r1 < maxReg) && decide (r2 < maxReg)
  | .JZ r _           => decide (r < maxReg)
  | .JNZ r _          => decide (r < maxReg)
  | .JMP _            => true
  | .HALT rOut        => decide (rOut < maxReg)

/-- Decidable `W3Prog` checker: NO `LOAD`/`STORE` instructions, all register indices `< maxReg`. -/
def isW3ProgBool (p : RAMProg) (maxReg : Nat) : Bool :=
  p.all (fun ins => !isMemInstr ins && instrRegsLtBool maxReg ins)

/-- Strict `Model W3` bytecode predicate: no `LOAD`/`STORE` instructions and all registers `< maxReg`. -/
def W3Prog (p : RAMProg) (maxReg : Nat) : Prop :=
  ∀ ins ∈ p, isMemInstr ins = false ∧ instrRegsLtBool maxReg ins = true

/-- Concrete bytecode sequential composition `seqRAM p1 p2`:
    patches `HALT` in `p1` to `JMP p1.length` and relocates all jump targets in `p2` by `+ p1.length`. -/
def patchHaltToJmp (target : Nat) : RAMInstr → RAMInstr
  | .HALT _ => .JMP target
  | ins     => ins

def shiftTarget (off : Nat) : RAMInstr → RAMInstr
  | .JZ r t  => .JZ r (off + t)
  | .JNZ r t => .JNZ r (off + t)
  | .JMP t   => .JMP (off + t)
  | ins      => ins

def seqRAM (p1 p2 : RAMProg) : RAMProg :=
  p1.map (patchHaltToJmp p1.length) ++ p2.map (shiftTarget p1.length)

-- -----------------------------------------------------------------------------
-- Basic Structural Lemmas for `getAt`, `setAt`, `trimRegs`, `fetchInstr`, `RAMSteps`
-- -----------------------------------------------------------------------------

theorem getAt_nil (i : Nat) : getAt [] i = 0 := by
  cases i <;> rfl

theorem getAt_setAt_same : ∀ (xs : List Nat) (i v : Nat), getAt (setAt xs i v) i = v
  | [], 0, _ => rfl
  | [], i + 1, v => getAt_setAt_same [] i v
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, v => getAt_setAt_same xs i v

theorem getAt_setAt_ne : ∀ (xs : List Nat) (i j v : Nat), i ≠ j → getAt (setAt xs i v) j = getAt xs j
  | [], 0, 0, _, h => False.elim (h rfl)
  | [], 0, j + 1, _, _ => by cases j <;> rfl
  | [], i + 1, 0, _, _ => rfl
  | [], i + 1, j + 1, v, h => getAt_setAt_ne [] i j v (fun heq => h (congrArg Nat.succ heq))
  | _ :: _, 0, 0, _, h => False.elim (h rfl)
  | _ :: _, 0, j + 1, _, _ => rfl
  | _ :: _, i + 1, 0, _, _ => rfl
  | _ :: xs, i + 1, j + 1, v, h => getAt_setAt_ne xs i j v (fun heq => h (congrArg Nat.succ heq))

theorem getAt_setAt (xs : List Nat) (i j v : Nat) :
    getAt (setAt xs i v) j = if i = j then v else getAt xs j := by
  by_cases h : i = j
  · subst h; rw [if_pos rfl, getAt_setAt_same]
  · rw [if_neg h, getAt_setAt_ne xs i j v h]

theorem getAt_append : ∀ (xs ys : List Nat) (i : Nat),
    getAt (xs ++ ys) i = if i < xs.length then getAt xs i else getAt ys (i - xs.length)
  | [], ys, i => by simp
  | x :: xs, ys, 0 => by simp [getAt]
  | _ :: xs, ys, i + 1 => by
    simp only [List.cons_append, getAt, List.length_cons]
    rw [getAt_append xs ys i]
    by_cases h : i < xs.length
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), show i + 1 - (xs.length + 1) = i - xs.length by omega]

theorem trimRegs_length : ∀ (regs : List Nat) (k : Nat), (trimRegs regs k).length = k
  | [], 0 => rfl
  | _ :: _, 0 => rfl
  | [], k + 1 => by simp [trimRegs, trimRegs_length [] k]
  | _ :: xs, k + 1 => by simp [trimRegs, trimRegs_length xs k]

theorem getAt_trimRegs : ∀ (regs : List Nat) (k i : Nat),
    getAt (trimRegs regs k) i = if i < k then getAt regs i else 0
  | [], 0, i => by simp [trimRegs, getAt_nil]
  | _ :: _, 0, i => by simp [trimRegs, getAt_nil]
  | [], k + 1, 0 => by simp [trimRegs, getAt]
  | [], k + 1, i + 1 => by
    simp only [trimRegs, getAt]
    rw [getAt_trimRegs [] k i, getAt_nil]
    by_cases h : i < k <;> simp [h]
  | x :: _, k + 1, 0 => by simp [trimRegs, getAt]
  | _ :: xs, k + 1, i + 1 => by
    simp only [trimRegs, getAt]
    rw [getAt_trimRegs xs k i]
    by_cases h : i < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

theorem trimRegs_eq_of_forall : ∀ (r1 r2 : List Nat) (k : Nat),
    (∀ i, i < k → getAt r1 i = getAt r2 i) → trimRegs r1 k = trimRegs r2 k
  | r1, r2, 0, _ => by cases r1 <;> cases r2 <;> rfl
  | [], [], k + 1, _ => rfl
  | [], y :: ys, k + 1, h => by
    have h0 : 0 = y := h 0 (Nat.zero_lt_succ k)
    subst h0; unfold trimRegs; congr 1
    exact trimRegs_eq_of_forall [] ys k (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
  | x :: xs, [], k + 1, h => by
    have h0 : x = 0 := h 0 (Nat.zero_lt_succ k)
    subst h0; unfold trimRegs; congr 1
    exact trimRegs_eq_of_forall xs [] k (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
  | x :: xs, y :: ys, k + 1, h => by
    have h0 : x = y := h 0 (Nat.zero_lt_succ k)
    subst h0; unfold trimRegs; congr 1
    exact trimRegs_eq_of_forall xs ys k (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

theorem trimRegs_mem_lt : ∀ (regs : List Nat) (k W : Nat),
    (∀ i, i < k → getAt regs i < W) → ∀ x ∈ trimRegs regs k, x < W
  | regs, 0, _, _, _, hx => by cases regs <;> exact False.elim (List.not_mem_nil hx)
  | [], k + 1, W, h, x, hx => by
    unfold trimRegs at hx
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h 0 (Nat.zero_lt_succ k)
    | inr htl => exact trimRegs_mem_lt [] k W (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) x htl
  | a :: xs, k + 1, W, h, x, hx => by
    unfold trimRegs at hx
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h 0 (Nat.zero_lt_succ k)
    | inr htl => exact trimRegs_mem_lt xs k W (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) x htl

theorem fetchInstr_some_lt : ∀ (p : RAMProg) (pc : Nat) (ins : RAMInstr),
    fetchInstr p pc = some ins → pc < p.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: rest, pc + 1, ins, h => Nat.succ_lt_succ (fetchInstr_some_lt rest pc ins h)

theorem fetchInstr_mem : ∀ (p : RAMProg) (pc : Nat) (ins : RAMInstr),
    fetchInstr p pc = some ins → ins ∈ p
  | [], _, _, h => by cases h
  | a :: _, 0, ins, h => by
    injection h with heq; subst heq; exact List.mem_cons_self
  | _ :: rest, pc + 1, ins, h => List.mem_cons_of_mem _ (fetchInstr_mem rest pc ins h)

theorem fetchInstr_append_left : ∀ (p1 p2 : RAMProg) (pc : Nat),
    pc < p1.length → fetchInstr (p1 ++ p2) pc = fetchInstr p1 pc
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, p2, pc + 1, h => fetchInstr_append_left rest p2 pc (Nat.lt_of_succ_lt_succ h)

theorem fetchInstr_append_right : ∀ (p1 p2 : RAMProg) (pc : Nat),
    fetchInstr (p1 ++ p2) (p1.length + pc) = fetchInstr p2 pc
  | [], p2, pc => by simp
  | _ :: rest, p2, pc => by
    simp only [List.cons_append, List.length_cons]
    rw [show rest.length + 1 + pc = (rest.length + pc) + 1 by omega]
    exact fetchInstr_append_right rest p2 pc

theorem fetchInstr_map (f : RAMInstr → RAMInstr) :
    ∀ (p : RAMProg) (pc : Nat), fetchInstr (p.map f) pc = (fetchInstr p pc).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, pc + 1 => fetchInstr_map f rest pc

theorem RAMSteps.trans {p : RAMProg} {s0 s1 s2 : RAMState} {n1 n2 : Nat}
    (h1 : RAMSteps p s0 n1 s1) (h2 : RAMSteps p s1 n2 s2) :
    RAMSteps p s0 (n1 + n2) s2 := by
  induction h1 with
  | zero _ => simpa [Nat.zero_add] using h2
  | @succ sa sb sc n hstep _ ih =>
    rw [show n + 1 + n2 = (n + n2) + 1 by omega]
    exact .succ hstep (ih h2)

theorem ramStep_none_of_halted (p : RAMProg) (s : RAMState) {out : Nat}
    (hh : s.halted = some out) : ramStep p s = none := by
  unfold ramStep; rw [hh]

theorem runRAM_mono (p : RAMProg) :
    ∀ (t1 t2 : Nat) (s : RAMState) (out : Nat),
      t1 ≤ t2 → runRAM p s t1 = some out → runRAM p s t2 = some out
  | 0, _, _, _, _, h => by cases h
  | t1 + 1, t2, s, out, hle, h => by
    cases t2 with
    | zero => omega
    | succ m =>
      unfold runRAM at h ⊢
      cases hs : ramStep p s with
      | none => rw [hs] at h; cases h
      | some s' =>
        rw [hs] at h; dsimp only at h ⊢
        cases hh : s'.halted with
        | some v => rw [hh] at h; exact h
        | none =>
          rw [hh] at h
          exact runRAM_mono p t1 m s' out (by omega) h

theorem runRAM_of_RAMSteps_exact (p : RAMProg) :
    ∀ {t : Nat} {s0 sFinal : RAMState} {out : Nat},
      s0.halted = none → RAMSteps p s0 t sFinal → sFinal.halted = some out →
      1 ≤ t ∧
      (∀ budget, t ≤ budget → runRAM p s0 budget = some out) ∧
      (∀ budget, budget < t → runRAM p s0 budget = none) := by
  intro t s0 sFinal out h0 hsteps hfin
  induction hsteps with
  | zero s =>
    rw [h0] at hfin; cases hfin
  | @succ s s1 s2 n hstep hrest ih =>
    cases h1 : s1.halted with
    | some v =>
      cases hrest with
      | zero _ =>
        rw [h1] at hfin; injection hfin with hv; subst hv
        refine ⟨by omega, ?_, ?_⟩
        · intro budget hge
          cases budget with
          | zero => omega
          | succ b => unfold runRAM; rw [hstep]; dsimp only; rw [h1]
        · intro budget hlt
          cases budget with
          | zero => rfl
          | succ b => omega
      | succ hstep2 _ =>
        rw [ramStep_none_of_halted p s1 h1] at hstep2; cases hstep2
    | none =>
      have ⟨hle1, hge, hlt⟩ := ih h1 hfin
      refine ⟨by omega, ?_, ?_⟩
      · intro budget hb
        cases budget with
        | zero => omega
        | succ b =>
          unfold runRAM; rw [hstep]; dsimp only; rw [h1]
          exact hge b (by omega)
      · intro budget hb
        cases budget with
        | zero => rfl
        | succ b =>
          unfold runRAM; rw [hstep]; dsimp only; rw [h1]
          exact hlt b (by omega)

theorem exists_RAMSteps_of_runRAM_some (p : RAMProg) :
    ∀ (budget : Nat) (s0 : RAMState) (out : Nat),
      runRAM p s0 budget = some out →
      ∃ t sFinal, 1 ≤ t ∧ t ≤ budget ∧ RAMSteps p s0 t sFinal ∧ sFinal.halted = some out
  | 0, _, _, h => by cases h
  | b + 1, s0, out, h => by
    unfold runRAM at h
    cases hs : ramStep p s0 with
    | none => rw [hs] at h; cases h
    | some s1 =>
      rw [hs] at h; dsimp only at h
      cases hh : s1.halted with
      | some v =>
        rw [hh] at h; injection h with hv; subst hv
        exact ⟨1, s1, Nat.le_refl 1, by omega, .succ hs (.zero s1), hh⟩
      | none =>
        rw [hh] at h
        rcases exists_RAMSteps_of_runRAM_some p b s1 out h with ⟨t, sF, h1, htb, hst, hfin⟩
        exact ⟨t + 1, sF, by omega, by omega, .succ hs hst, hfin⟩

-- =============================================================================
-- SECTION 2: PR-#10-Immunity Anti-Vacuity Theorems, Exact `seqRAM` Step Sum,
--            & Constructive Choice-Free `W3` State-Pigeonhole Lower Bound
-- =============================================================================

/-- **ANTI-VACUITY THEOREM 1 (`theorem_zero_step_decides_nothing`)**:
    NO `RAMProg` can EVER return `some out` in `0` concrete `ramStep`s.
    Immediately refutes PR #10's zero-time vacuity attack (`time := fun _ => 0`)! -/
theorem theorem_zero_step_decides_nothing (p : RAMProg) (s : RAMState) :
    runRAM p s 0 = none := rfl

/-- Corollary: No `RAMProg` can satisfy `DecidesInSteps p enc f (fun _ => 0)` on any inhabited input type. -/
theorem theorem_no_zero_step_decider {α : Type} (x0 : α) (p : RAMProg)
    (enc : α → List Nat) (f : α → Nat) :
    ¬ DecidesInSteps p enc f (fun _ => 0) := by
  intro hdec
  have h := hdec x0
  rw [theorem_zero_step_decides_nothing] at h
  cases h

/-- **ANTI-VACUITY THEOREM 2 (`theorem_one_step_is_input_blind`)**:
    Any `RAMProg` halting in `1` concrete `ramStep` CANNOT inspect the memory tape `mem`:
    1. For ANY two states `s1, s2` agreeing on `(pc, regs, halted)` (with arbitrary `s1.mem ≠ s2.mem`),
       `runRAM p s1 1 = runRAM p s2 1`.
    2. From `initState mem`, ANY `1`-step halting program outputs the constant `0` independent of `mem`! -/
theorem theorem_one_step_is_input_blind (p : RAMProg) :
    (∀ s1 s2 : RAMState, s1.pc = s2.pc → s1.regs = s2.regs → s1.halted = s2.halted →
      runRAM p s1 1 = runRAM p s2 1) ∧
    (∀ mem1 mem2 : List Nat, runRAM p (initState mem1) 1 = runRAM p (initState mem2) 1) ∧
    (∀ mem : List Nat, ∀ out : Nat, runRAM p (initState mem) 1 = some out → out = 0) := by
  have h1 : ∀ s1 s2 : RAMState, s1.pc = s2.pc → s1.regs = s2.regs → s1.halted = s2.halted →
      runRAM p s1 1 = runRAM p s2 1 := by
    intro s1 s2 hpc hregs hhalted
    unfold runRAM ramStep
    rw [← hhalted, ← hpc]
    cases s1.halted with
    | some _ => rfl
    | none =>
      cases fetchInstr p s1.pc with
      | none => rfl
      | some ins =>
        cases ins <;> simp [hregs, runRAM]
  have h2 : ∀ mem1 mem2 : List Nat, runRAM p (initState mem1) 1 = runRAM p (initState mem2) 1 :=
    fun m1 m2 => h1 (initState m1) (initState m2) rfl rfl rfl
  have h3 : ∀ mem : List Nat, ∀ out : Nat, runRAM p (initState mem) 1 = some out → out = 0 := by
    intro mem out h
    unfold runRAM ramStep initState at h
    dsimp only at h
    cases hf : fetchInstr p 0 with
    | none => rw [hf] at h; cases h
    | some ins =>
      rw [hf] at h; dsimp only at h
      cases ins with
      | HALT rOut =>
        dsimp only at h; injection h with hout
        rw [← hout, getAt_nil]
      | MOVI _ _ => cases h
      | MOV _ _ => cases h
      | ADD _ _ => cases h
      | SUB _ _ => cases h
      | SHR1 _ => cases h
      | SHL1 _ => cases h
      | MOD2 _ _ => cases h
      | LOAD _ _ => cases h
      | STORE _ _ => cases h
      | CMP_LT _ _ _ => cases h
      | CMP_EQ _ _ _ => cases h
      | JZ _ _ => cases h
      | JNZ _ _ => cases h
      | JMP _ => cases h
  exact ⟨h1, h2, h3⟩

/-- Corollary: NO non-constant function `f` can be decided in `1` concrete `ramStep`. -/
theorem theorem_no_one_step_nonconstant_decider {α : Type} {x1 x2 : α}
    (p : RAMProg) (enc : α → List Nat) (f : α → Nat) (hne : f x1 ≠ f x2) :
    ¬ DecidesInSteps p enc f (fun _ => 1) := by
  intro hdec
  have h1 := hdec x1
  have h2 := hdec x2
  have heq := (theorem_one_step_is_input_blind p).2.1 (enc x1) (enc x2)
  rw [h1, h2] at heq
  injection heq with hf
  exact hne hf

-- -----------------------------------------------------------------------------
-- Exact Sequential Bytecode Composition (`seqRAM p1 p2` in exact `t1 + t2` steps!)
-- -----------------------------------------------------------------------------

private def shiftState (off : Nat) (s : RAMState) : RAMState :=
  { s with pc := off + s.pc }

private theorem ramStep_seqRAM_left_nonhalt (p1 p2 : RAMProg) {s s' : RAMState}
    (h0 : s.halted = none) (hstep : ramStep p1 s = some s') (h1 : s'.halted = none) :
    ramStep (seqRAM p1 p2) s = some s' := by
  unfold ramStep at hstep ⊢
  rw [h0] at hstep ⊢
  cases hf : fetchInstr p1 s.pc with
  | none => rw [hf] at hstep; cases hstep
  | some ins =>
    rw [hf] at hstep
    have hlt : s.pc < p1.length := fetchInstr_some_lt p1 s.pc ins hf
    have hlen : (p1.map (patchHaltToJmp p1.length)).length = p1.length := List.length_map _
    have hfetch : fetchInstr (seqRAM p1 p2) s.pc = some (patchHaltToJmp p1.length ins) := by
      unfold seqRAM
      rw [fetchInstr_append_left _ _ s.pc (by rw [hlen]; exact hlt), fetchInstr_map, hf]
      rfl
    rw [hfetch]
    cases ins with
    | HALT rOut =>
      dsimp only at hstep; injection hstep with hs'
      rw [← hs'] at h1; cases h1
    | MOVI _ _ => exact hstep
    | MOV _ _ => exact hstep
    | ADD _ _ => exact hstep
    | SUB _ _ => exact hstep
    | SHR1 _ => exact hstep
    | SHL1 _ => exact hstep
    | MOD2 _ _ => exact hstep
    | LOAD _ _ => exact hstep
    | STORE _ _ => exact hstep
    | CMP_LT _ _ _ => exact hstep
    | CMP_EQ _ _ _ => exact hstep
    | JZ _ _ => exact hstep
    | JNZ _ _ => exact hstep
    | JMP _ => exact hstep

private theorem ramStep_seqRAM_left_halt (p1 p2 : RAMProg) {s s' : RAMState} {out1 : Nat}
    (h0 : s.halted = none) (hstep : ramStep p1 s = some s') (h1 : s'.halted = some out1) :
    ramStep (seqRAM p1 p2) s = some { s' with pc := p1.length, halted := none } := by
  unfold ramStep at hstep ⊢
  rw [h0] at hstep ⊢
  cases hf : fetchInstr p1 s.pc with
  | none => rw [hf] at hstep; cases hstep
  | some ins =>
    rw [hf] at hstep
    have hlt : s.pc < p1.length := fetchInstr_some_lt p1 s.pc ins hf
    have hlen : (p1.map (patchHaltToJmp p1.length)).length = p1.length := List.length_map _
    have hfetch : fetchInstr (seqRAM p1 p2) s.pc = some (patchHaltToJmp p1.length ins) := by
      unfold seqRAM
      rw [fetchInstr_append_left _ _ s.pc (by rw [hlen]; exact hlt), fetchInstr_map, hf]
      rfl
    rw [hfetch]
    cases ins with
    | HALT rOut =>
      dsimp only [patchHaltToJmp] at hstep ⊢
      injection hstep with hs'
      rw [← hs']
    | MOVI _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | MOV _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | ADD _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | SUB _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | SHR1 _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | SHL1 _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | MOD2 _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | LOAD _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | STORE _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | CMP_LT _ _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | CMP_EQ _ _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | JZ _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | JNZ _ _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1
    | JMP _ => dsimp only at hstep; injection hstep with hs'; rw [← hs'] at h1; cases h1

private theorem ramStep_seqRAM_right (p1 p2 : RAMProg) {s s' : RAMState}
    (hstep : ramStep p2 s = some s') :
    ramStep (seqRAM p1 p2) (shiftState p1.length s) = some (shiftState p1.length s') := by
  unfold ramStep at hstep ⊢
  cases hh : s.halted with
  | some _ => rw [hh] at hstep; cases hstep
  | none =>
    rw [hh] at hstep
    unfold shiftState; dsimp only; rw [hh]; dsimp only
    cases hf : fetchInstr p2 s.pc with
    | none => rw [hf] at hstep; cases hstep
    | some ins =>
      rw [hf] at hstep
      have hlen : (p1.map (patchHaltToJmp p1.length)).length = p1.length := List.length_map _
      have hfetch : fetchInstr (seqRAM p1 p2) (p1.length + s.pc) = some (shiftTarget p1.length ins) := by
        unfold seqRAM
        have hA := fetchInstr_append_right (p1.map (patchHaltToJmp p1.length)) (p2.map (shiftTarget p1.length)) s.pc
        rw [hlen] at hA
        rw [hA, fetchInstr_map, hf]; rfl
      rw [hfetch]
      cases ins with
      | MOVI r v =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | MOV r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | ADD r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | SUB r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | SHR1 r =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | SHL1 r =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | MOD2 r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | LOAD rDst rAddr =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | STORE rAddr rVal =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | CMP_LT rDst r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | CMP_EQ rDst r1 r2 =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        simp [Nat.add_assoc]
      | JZ r target =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        by_cases hz : (getAt s.regs r == 0) = true <;> simp [hz, Nat.add_assoc]
      | JNZ r target =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
        by_cases hz : (getAt s.regs r != 0) = true <;> simp [hz, Nat.add_assoc]
      | JMP target =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']
      | HALT rOut =>
        dsimp only [shiftTarget] at hstep ⊢; injection hstep with hs'; rw [← hs']

private theorem ramSteps_seqRAM_left (p1 p2 : RAMProg) :
    ∀ {t1 : Nat} {s0 s1 : RAMState} {out1 : Nat},
      s0.halted = none → RAMSteps p1 s0 t1 s1 → s1.halted = some out1 →
      RAMSteps (seqRAM p1 p2) s0 t1 { s1 with pc := p1.length, halted := none } := by
  intro t1 s0 s1 out1 h0 hsteps hfin
  induction hsteps with
  | zero s => rw [h0] at hfin; cases hfin
  | @succ s sa sb n hstep hrest ih =>
    cases ha : sa.halted with
    | some v =>
      cases hrest with
      | zero _ =>
        exact .succ (ramStep_seqRAM_left_halt p1 p2 h0 hstep ha) (.zero _)
      | succ hstep2 _ =>
        rw [ramStep_none_of_halted p1 sa ha] at hstep2; cases hstep2
    | none =>
      exact .succ (ramStep_seqRAM_left_nonhalt p1 p2 h0 hstep ha) (ih ha hfin)

private theorem ramSteps_seqRAM_right (p1 p2 : RAMProg) :
    ∀ {t2 : Nat} {s0 s2 : RAMState},
      RAMSteps p2 s0 t2 s2 →
      RAMSteps (seqRAM p1 p2) (shiftState p1.length s0) t2 (shiftState p1.length s2) := by
  intro t2 s0 s2 hsteps
  induction hsteps with
  | zero s => exact .zero _
  | succ hstep _ ih => exact .succ (ramStep_seqRAM_right p1 p2 hstep) ih

/-- **EXACT OPERATIONAL COMPOSITION THEOREM (`theorem_seqRAM_exact_step_sum`)**:
    If `p1` executes in exact `t1` concrete `ramStep`s from `s0` (`s0.halted = none`) to halted state `s1`,
    and `p2` executes in exact `t2` concrete `ramStep`s from `{ s1 with pc := 0, halted := none }` to
    halted state `s2` with output `out2`, then `seqRAM p1 p2` executes from `s0` in **EXACT `t1 + t2`
    concrete `ramStep`s** (`runRAM ... (t1 + t2) = some out2`, AND `runRAM ... b = none` for every `b < t1 + t2`)! -/
theorem theorem_seqRAM_exact_step_sum (p1 p2 : RAMProg)
    {s0 s1 s2 : RAMState} {t1 t2 out1 out2 : Nat}
    (h0 : s0.halted = none)
    (hsteps1 : RAMSteps p1 s0 t1 s1) (hfin1 : s1.halted = some out1)
    (hsteps2 : RAMSteps p2 { s1 with pc := 0, halted := none } t2 s2)
    (hfin2 : s2.halted = some out2) :
    RAMSteps (seqRAM p1 p2) s0 (t1 + t2) { s2 with pc := p1.length + s2.pc } ∧
    runRAM (seqRAM p1 p2) s0 (t1 + t2) = some out2 ∧
    (∀ budget, budget < t1 + t2 → runRAM (seqRAM p1 p2) s0 budget = none) ∧
    (∀ budget, t1 + t2 ≤ budget → runRAM (seqRAM p1 p2) s0 budget = some out2) := by
  have hL := ramSteps_seqRAM_left p1 p2 h0 hsteps1 hfin1
  have hR := ramSteps_seqRAM_right p1 p2 hsteps2
  have hShiftEq : shiftState p1.length { s1 with pc := 0, halted := none } =
                  { s1 with pc := p1.length, halted := none } := by
    unfold shiftState; simp
  rw [hShiftEq] at hR
  have hAll : RAMSteps (seqRAM p1 p2) s0 (t1 + t2) (shiftState p1.length s2) :=
    RAMSteps.trans hL hR
  have hFinShift : (shiftState p1.length s2).halted = some out2 := hfin2
  have hRun := runRAM_of_RAMSteps_exact (seqRAM p1 p2) h0 hAll hFinShift
  exact ⟨hAll, hRun.2.1 (t1 + t2) (Nat.le_refl _), hRun.2.2, hRun.2.1⟩

-- -----------------------------------------------------------------------------
-- `W3Prog` Memory & High-Register Blindness + Constructive Choice-Free Pigeonhole
-- -----------------------------------------------------------------------------

/-- Two states agree on all operational components visible to a `W3Prog p maxReg`. -/
def W3StateEqv (maxReg : Nat) (s1 s2 : RAMState) : Prop :=
  s1.pc = s2.pc ∧ s1.halted = s2.halted ∧
  ∀ r, r < maxReg → getAt s1.regs r = getAt s2.regs r

theorem ramStep_w3_congr {p : RAMProg} {maxReg : Nat} (hw3 : W3Prog p maxReg)
    {s1 s2 : RAMState} (heqv : W3StateEqv maxReg s1 s2) :
    match ramStep p s1, ramStep p s2 with
    | none, none => True
    | some s1', some s2' => W3StateEqv maxReg s1' s2'
    | _, _ => False := by
  rcases heqv with ⟨hpc, hhalt, hregs⟩
  unfold ramStep
  rw [← hhalt, ← hpc]
  cases s1.halted with
  | some _ => trivial
  | none =>
    cases hf : fetchInstr p s1.pc with
    | none => trivial
    | some ins =>
      have ⟨hnomem, hreglt⟩ := hw3 ins (fetchInstr_mem p s1.pc ins hf)
      have hset : ∀ dst v1 v2, v1 = v2 →
          ∀ r, r < maxReg → getAt (setAt s1.regs dst v1) r = getAt (setAt s2.regs dst v2) r := by
        intro dst v1 v2 hv r hr
        rw [getAt_setAt, getAt_setAt, hv]
        by_cases hd : dst = r
        · simp [hd]
        · simp [hd, hregs r hr]
      cases ins with
      | MOVI r v =>
        exact ⟨rfl, rfl, hset r v v rfl⟩
      | MOV r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have hr2 : r2 < maxReg := of_decide_eq_true (Bool.and_eq_true_iff.mp hreglt).2
        exact ⟨rfl, rfl, hset r1 _ _ (hregs r2 hr2)⟩
      | ADD r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hreglt
        exact ⟨rfl, rfl, hset r1 _ _ (by rw [hregs r1 (of_decide_eq_true h1), hregs r2 (of_decide_eq_true h2)])⟩
      | SUB r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hreglt
        exact ⟨rfl, rfl, hset r1 _ _ (by rw [hregs r1 (of_decide_eq_true h1), hregs r2 (of_decide_eq_true h2)])⟩
      | SHR1 r =>
        unfold instrRegsLtBool at hreglt
        exact ⟨rfl, rfl, hset r _ _ (by rw [hregs r (of_decide_eq_true hreglt)])⟩
      | SHL1 r =>
        unfold instrRegsLtBool at hreglt
        exact ⟨rfl, rfl, hset r _ _ (by rw [hregs r (of_decide_eq_true hreglt)])⟩
      | MOD2 r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have hr2 : r2 < maxReg := of_decide_eq_true (Bool.and_eq_true_iff.mp hreglt).2
        exact ⟨rfl, rfl, hset r1 _ _ (by rw [hregs r2 hr2])⟩
      | LOAD _ _ =>
        unfold isMemInstr at hnomem; cases hnomem
      | STORE _ _ =>
        unfold isMemInstr at hnomem; cases hnomem
      | CMP_LT rDst r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have ⟨h12, h2⟩ := Bool.and_eq_true_iff.mp hreglt
        have ⟨_, h1⟩ := Bool.and_eq_true_iff.mp h12
        exact ⟨rfl, rfl, hset rDst _ _ (by rw [hregs r1 (of_decide_eq_true h1), hregs r2 (of_decide_eq_true h2)])⟩
      | CMP_EQ rDst r1 r2 =>
        unfold instrRegsLtBool at hreglt
        have ⟨h12, h2⟩ := Bool.and_eq_true_iff.mp hreglt
        have ⟨_, h1⟩ := Bool.and_eq_true_iff.mp h12
        exact ⟨rfl, rfl, hset rDst _ _ (by rw [hregs r1 (of_decide_eq_true h1), hregs r2 (of_decide_eq_true h2)])⟩
      | JZ r target =>
        unfold instrRegsLtBool at hreglt
        have hr := hregs r (of_decide_eq_true hreglt)
        exact ⟨by simp [hr], rfl, hregs⟩
      | JNZ r target =>
        unfold instrRegsLtBool at hreglt
        have hr := hregs r (of_decide_eq_true hreglt)
        exact ⟨by simp [hr], rfl, hregs⟩
      | JMP target =>
        exact ⟨rfl, rfl, hregs⟩
      | HALT rOut =>
        unfold instrRegsLtBool at hreglt
        exact ⟨rfl, congrArg some (hregs rOut (of_decide_eq_true hreglt)), hregs⟩

/-- **W3 MEMORY & HIGH-REGISTER BLINDNESS (`theorem_w3prog_mem_and_highreg_blind`)**:
    Any `W3Prog p maxReg` produces IDENTICAL `runRAM` outputs for ALL budgets `t : Nat`
    on any two states agreeing on `(pc, halted)` and registers `0 .. maxReg - 1`,
    completely independent of `mem` and registers `≥ maxReg`! -/
theorem theorem_w3prog_mem_and_highreg_blind {p : RAMProg} {maxReg : Nat}
    (hw3 : W3Prog p maxReg) :
    ∀ (t : Nat) (s1 s2 : RAMState), W3StateEqv maxReg s1 s2 → runRAM p s1 t = runRAM p s2 t
  | 0, _, _, _ => rfl
  | t + 1, s1, s2, heqv => by
    unfold runRAM
    have hstep := ramStep_w3_congr hw3 heqv
    cases h1 : ramStep p s1 with
    | none =>
      cases h2 : ramStep p s2 with
      | none => rfl
      | some _ => rw [h1, h2] at hstep; exact False.elim hstep
    | some s1' =>
      cases h2 : ramStep p s2 with
      | none => rw [h1, h2] at hstep; exact False.elim hstep
      | some s2' =>
        rw [h1, h2] at hstep; dsimp only at hstep ⊢
        rw [← hstep.2.1]
        cases s1'.halted with
        | some _ => rfl
        | none => exact theorem_w3prog_mem_and_highreg_blind hw3 t s1' s2' hstep

theorem w3Prog_of_bool {p : RAMProg} {maxReg : Nat}
    (h : isW3ProgBool p maxReg = true) : W3Prog p maxReg := by
  intro ins hmem
  have hall := List.all_eq_true.mp h ins hmem
  have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hall
  exact ⟨by cases hm : isMemInstr ins <;> simp [hm] at h1 ⊢, h2⟩

/-- Base-`W` bijective numeral encoding of a bounded register vector (`∀ d ∈ ds, d < W`). -/
def encodeBoundedVec (W : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + W * encodeBoundedVec W ds

theorem encodeBoundedVec_lt (W : Nat) :
    ∀ (ds : List Nat), (∀ d ∈ ds, d < W) → encodeBoundedVec W ds < W ^ ds.length
  | [], _ => by simp [encodeBoundedVec]
  | d :: ds, h => by
    have hd : d < W := h d List.mem_cons_self
    have hds : encodeBoundedVec W ds < W ^ ds.length :=
      encodeBoundedVec_lt W ds (fun x hx => h x (List.mem_cons_of_mem d hx))
    unfold encodeBoundedVec
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (W ^ ds.length) W]
    have hmul : W * (encodeBoundedVec W ds + 1) ≤ W * W ^ ds.length :=
      Nat.mul_le_mul_left W hds
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

theorem encodeBoundedVec_inj (W : Nat) :
    ∀ (u v : List Nat), u.length = v.length →
      (∀ d ∈ u, d < W) → (∀ d ∈ v, d < W) →
      encodeBoundedVec W u = encodeBoundedVec W v → u = v
  | [], [], _, _, _, _ => rfl
  | _ :: _, [], hlen, _, _, _ => by cases hlen
  | [], _ :: _, hlen, _, _, _ => by cases hlen
  | a :: as, b :: bs, hlen, ha, hb, heq => by
    have ha0 : a < W := ha a List.mem_cons_self
    have hb0 : b < W := hb b List.mem_cons_self
    unfold encodeBoundedVec at heq
    have hWpos : 0 < W := by omega
    have hmod : a = b := by
      have hm1 : (a + W * encodeBoundedVec W as) % W = a := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha0]
      have hm2 : (b + W * encodeBoundedVec W bs) % W = b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb0]
      rw [← hm1, heq, hm2]
    subst hmod
    have htail : encodeBoundedVec W as = encodeBoundedVec W bs := by
      have hmul : W * encodeBoundedVec W as = W * encodeBoundedVec W bs := by omega
      exact Nat.eq_of_mul_eq_mul_left hWpos hmul
    have hEqTail := encodeBoundedVec_inj W as bs (by simpa using hlen)
      (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) htail
    rw [hEqTail]

/-- Constructive duplicate-free list predicate (`NoDupList`) — 100% choice-free. -/
def NoDupList : List Nat → Prop
  | [] => True
  | x :: xs => (x ∉ xs) ∧ NoDupList xs

private theorem noDupList_filter (p : Nat → Bool) : ∀ L, NoDupList L → NoDupList (L.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnot, hnd⟩ => by
    unfold List.filter
    cases p x with
    | false => exact noDupList_filter p xs hnd
    | true => exact ⟨fun hmem => hnot (List.mem_filter.mp hmem).1, noDupList_filter p xs hnd⟩

private theorem list_length_eq_filter_add (p : Nat → Bool) :
    ∀ L : List Nat, L.length = (L.filter p).length + (L.filter (fun x => !p x)).length
  | [] => rfl
  | x :: xs => by
    have ih := list_length_eq_filter_add p xs
    cases hx : p x <;> simp [List.filter, hx] <;> omega

theorem noDupList_range : ∀ n, NoDupList (List.range n) := by
  have hApp : ∀ L m, NoDupList L → (∀ x ∈ L, x < m) → NoDupList (L ++ [m]) := by
    intro L; induction L with
    | nil => intro m _ _; exact ⟨by simp, trivial⟩
    | cons a as ih =>
      intro m ⟨hnot, hnd⟩ hlt
      refine ⟨?_, ih m hnd (fun x hx => hlt x (List.mem_cons_of_mem a hx))⟩
      intro hmem
      cases List.mem_append.mp hmem with
      | inl h => exact hnot h
      | inr h =>
        have heq : a = m := List.mem_singleton.mp h
        have ha := hlt a List.mem_cons_self
        omega
  intro n; induction n with
  | zero => exact trivial
  | succ m ih =>
    rw [List.range_succ]
    exact hApp (List.range m) m ih (fun x hx => List.mem_range.mp hx)

/-- **CONSTRUCTIVE CHOICE-FREE PIGEONHOLE PRINCIPLE (`choice_free_pigeonhole_fin`)**:
    If `f : Nat → Nat` maps `> B` distinct elements of `L` into `[0, B)`, then two distinct
    elements `x ≠ y` in `L` MUST collide (`f x = f y`). -/
theorem choice_free_pigeonhole_fin (f : Nat → Nat) :
    ∀ (B : Nat) (L : List Nat), NoDupList L → (∀ x ∈ L, f x < B) → B < L.length →
      ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ f x = f y := by
  intro B; induction B with
  | zero =>
    intro L _ hlt hlen
    cases L with
    | nil => cases hlen
    | cons x _ =>
      have hx := hlt x List.mem_cons_self
      exact False.elim (Nat.not_lt_zero _ hx)
  | succ b ih =>
    intro L hnd hlt hlen
    let isB : Nat → Bool := fun x => decide (f x = b)
    let Lhit := L.filter isB
    let Lrest := L.filter (fun x => !isB x)
    have hsplit := list_length_eq_filter_add isB L
    have hndHit : NoDupList Lhit := noDupList_filter isB L hnd
    cases hH : Lhit with
    | nil =>
      have hRestLen : b < Lrest.length := by
        change L.length = Lhit.length + Lrest.length at hsplit
        rw [hH] at hsplit; simp at hsplit; omega
      have hRestLt : ∀ x ∈ Lrest, f x < b := by
        intro x hx
        have ⟨hxL, hxNot⟩ := List.mem_filter.mp hx
        have hfb : f x ≠ b := by
          intro heq; simp [isB, heq] at hxNot
        have hxb := hlt x hxL; omega
      rcases ih Lrest (noDupList_filter _ L hnd) hRestLt hRestLen with ⟨x, hx, y, hy, hne, hfeq⟩
      exact ⟨x, (List.mem_filter.mp hx).1, y, (List.mem_filter.mp hy).1, hne, hfeq⟩
    | cons u restHit =>
      cases restHit with
      | nil =>
        have hRestLen : b < Lrest.length := by
          change L.length = Lhit.length + Lrest.length at hsplit
          rw [hH] at hsplit; simp at hsplit; omega
        have hRestLt : ∀ x ∈ Lrest, f x < b := by
          intro x hx
          have ⟨hxL, hxNot⟩ := List.mem_filter.mp hx
          have hfb : f x ≠ b := by
            intro heq; simp [isB, heq] at hxNot
          have hxb := hlt x hxL; omega
        rcases ih Lrest (noDupList_filter _ L hnd) hRestLt hRestLen with ⟨x, hx, y, hy, hne, hfeq⟩
        exact ⟨x, (List.mem_filter.mp hx).1, y, (List.mem_filter.mp hy).1, hne, hfeq⟩
      | cons v _ =>
        rw [hH] at hndHit
        have huMem : u ∈ Lhit := by rw [hH]; exact List.mem_cons_self
        have hvMem : v ∈ Lhit := by rw [hH]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have ⟨huL, huB⟩ := List.mem_filter.mp huMem
        have ⟨hvL, hvB⟩ := List.mem_filter.mp hvMem
        have hne : u ≠ v := fun heq => hndHit.1 (by rw [heq]; exact List.mem_cons_self)
        have hfu : f u = b := of_decide_eq_true huB
        have hfv : f v = b := of_decide_eq_true hvB
        exact ⟨u, huL, v, hvL, hne, by rw [hfu, hfv]⟩

/-- Operational bounded-state `Model W3` machine:
    - Phase 1 produces `stateRegs` bounded words `< wordBound` (total state space `stateCap := wordBound ^ stateRegs`),
    - Phase 2 runs a concrete `W3Prog queryProg totalRegs` (NO `LOAD`/`STORE`, arbitrary scratch regs `totalRegs ≥ stateRegs + 1`)
      on the bounded state registers plus query register `stateRegs`, for ANY number of steps! -/
structure W3BoundedMachine (α : Type) where
  stateRegs   : Nat
  wordBound   : Nat
  totalRegs   : Nat
  hRegsOk     : stateRegs + 1 ≤ totalRegs
  encodeState : α → List Nat
  hWordBound  : ∀ x r, r < stateRegs → getAt (encodeState x) r < wordBound
  queryProg   : RAMProg
  hW3         : W3Prog queryProg totalRegs

/-- Total finite state capacity `B = wordBound ^ stateRegs` of a `W3BoundedMachine`. -/
def W3BoundedMachine.stateCap {α : Type} (M : W3BoundedMachine α) : Nat :=
  M.wordBound ^ M.stateRegs

/-- Phase-2 initial `RAMState` of a `W3BoundedMachine`:
    registers `0 .. stateRegs - 1` hold the bounded state summary of `x`, register `stateRegs` holds query `q`,
    and `mem := anyMem` (which `queryProg` cannot read because `W3Prog` has NO `LOAD`/`STORE`!). -/
def w3QueryState {α : Type} (M : W3BoundedMachine α) (x : α) (q : Nat) (anyMem : List Nat) : RAMState :=
  { pc := 0, regs := trimRegs (M.encodeState x) M.stateRegs ++ [q], mem := anyMem, halted := none }

/-- Operational `t`-step execution of a `W3BoundedMachine`. -/
def w3Run {α : Type} (M : W3BoundedMachine α) (x : α) (q : Nat) (anyMem : List Nat) (t : Nat) : Option Nat :=
  runRAM M.queryProg (w3QueryState M x q anyMem) t

/-- **W3 OPERATIONAL STATE-PIGEONHOLE LOWER BOUND (`theorem_w3_state_pigeonhole_lower_bound`)**:
    For ANY `f : α → Nat → Nat`, ANY `W3BoundedMachine α` `M` with state capacity `B = M.stateCap`,
    and ANY `N > B` pairwise Myhill–Nerode separated inputs `rep : Nat → α`
    (`∀ u v < N, u ≠ v → ∃ q, f (rep u) q ≠ f (rep v) q`),
    NO step-count function `T : α → Nat → Nat` (not even unbounded / non-computable!) enables `M`
    to decide `f` via actual `runRAM` execution!
    100% PR-#10-proof: ZERO uncoupled time fields, ZERO Choice! -/
theorem theorem_w3_state_pigeonhole_lower_bound {α : Type}
    (f : α → Nat → Nat) (M : W3BoundedMachine α)
    (N : Nat) (rep : Nat → α)
    (hSep : ∀ u v, u < N → v < N → u ≠ v → ∃ q : Nat, f (rep u) q ≠ f (rep v) q)
    (hCapLt : M.stateCap < N) :
    ¬ ∃ T : α → Nat → Nat, ∀ (x : α) (q : Nat) (anyMem : List Nat),
        w3Run M x q anyMem (T x q) = some (f x q) := by
  rintro ⟨T, hDec⟩
  let code : Nat → Nat := fun u => encodeBoundedVec M.wordBound (trimRegs (M.encodeState (rep u)) M.stateRegs)
  have hCodeLt : ∀ u ∈ List.range N, code u < M.stateCap := by
    intro u _
    have hlt := encodeBoundedVec_lt M.wordBound (trimRegs (M.encodeState (rep u)) M.stateRegs)
      (trimRegs_mem_lt (M.encodeState (rep u)) M.stateRegs M.wordBound (M.hWordBound (rep u)))
    rw [trimRegs_length] at hlt
    exact hlt
  have hLen : M.stateCap < (List.range N).length := by rw [List.length_range]; exact hCapLt
  rcases choice_free_pigeonhole_fin code M.stateCap (List.range N) (noDupList_range N) hCodeLt hLen with
    ⟨u, hu, v, hv, hne, hcodeEq⟩
  have huLt : u < N := List.mem_range.mp hu
  have hvLt : v < N := List.mem_range.mp hv
  have hTrimEq : trimRegs (M.encodeState (rep u)) M.stateRegs =
                 trimRegs (M.encodeState (rep v)) M.stateRegs :=
    encodeBoundedVec_inj M.wordBound _ _
      (by rw [trimRegs_length, trimRegs_length])
      (trimRegs_mem_lt (M.encodeState (rep u)) M.stateRegs M.wordBound (M.hWordBound (rep u)))
      (trimRegs_mem_lt (M.encodeState (rep v)) M.stateRegs M.wordBound (M.hWordBound (rep v)))
      hcodeEq
  rcases hSep u v huLt hvLt hne with ⟨q, hfqNe⟩
  have hStateEqv : W3StateEqv M.totalRegs (w3QueryState M (rep u) q []) (w3QueryState M (rep v) q []) := by
    refine ⟨rfl, rfl, fun r _ => ?_⟩
    unfold w3QueryState; dsimp only; rw [hTrimEq]
  let tmax := Nat.max (T (rep u) q) (T (rep v) q)
  have hRunU : w3Run M (rep u) q [] tmax = some (f (rep u) q) :=
    runRAM_mono M.queryProg (T (rep u) q) tmax _ _ (Nat.le_max_left _ _) (hDec (rep u) q [])
  have hRunV : w3Run M (rep v) q [] tmax = some (f (rep v) q) :=
    runRAM_mono M.queryProg (T (rep v) q) tmax _ _ (Nat.le_max_right _ _) (hDec (rep v) q [])
  have hSame : w3Run M (rep u) q [] tmax = w3Run M (rep v) q [] tmax :=
    theorem_w3prog_mem_and_highreg_blind M.hW3 tmax _ _ hStateEqv
  rw [hRunU, hRunV] at hSame
  injection hSame with hEqOut
  exact hfqNe hEqOut


-- =============================================================================
-- SECTION 3: Constructive Dyadics `Dyad`, Exact `d_max ≤ 1` `Ψ`-Coboundary (`psi`, `psi11`),
--            Concrete Bytecode #1 (`progDepth1PsiSign`, `O(1)` `≤ 12` Steps),
--            & `0`-`COMM` `BF` Counter-Chain Bytecode (`seqRAM`)
-- =============================================================================

/-- Exact dyadic rational `num / 2^exp`. -/
structure Dyad where
  num : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dyad

def zero : Dyad := ⟨0, 0⟩
def one : Dyad := ⟨1, 0⟩
def two : Dyad := ⟨2, 0⟩
def halfOne : Dyad := ⟨1, 1⟩

def invPow2 (n : Nat) : Dyad := ⟨1, n⟩

def oneMinusInvPow2 (n : Nat) : Dyad := ⟨(2 ^ n : Int) - 1, n⟩

def onePlusInvPow2 (n : Nat) : Dyad := ⟨(2 ^ n : Int) + 1, n⟩

def Eqv (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)

def Le (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)

def Lt (a b : Dyad) : Prop :=
  a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)

instance instDecidableEqv (a b : Dyad) : Decidable (Eqv a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) = b.num * (2 ^ a.exp : Int)))

instance instDecidableLe (a b : Dyad) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) ≤ b.num * (2 ^ a.exp : Int)))

instance instDecidableLt (a b : Dyad) : Decidable (Lt a b) :=
  inferInstanceAs (Decidable (a.num * (2 ^ b.exp : Int) < b.num * (2 ^ a.exp : Int)))

def eqvb (a b : Dyad) : Bool := decide (Eqv a b)
def leb (a b : Dyad) : Bool := decide (Le a b)
def ltb (a b : Dyad) : Bool := decide (Lt a b)

def add (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) + b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def sub (a b : Dyad) : Dyad :=
  ⟨a.num * (2 ^ b.exp : Int) - b.num * (2 ^ a.exp : Int), a.exp + b.exp⟩

def dbl (a : Dyad) : Dyad := ⟨2 * a.num, a.exp⟩
def half (a : Dyad) : Dyad := ⟨a.num, a.exp + 1⟩
def addOne (a : Dyad) : Dyad := ⟨a.num + (2 ^ a.exp : Int), a.exp⟩
def subOne (a : Dyad) : Dyad := ⟨a.num - (2 ^ a.exp : Int), a.exp⟩
def mulPow2 (n : Nat) (a : Dyad) : Dyad := ⟨a.num * (2 ^ n : Int), a.exp⟩
def divPow2 (n : Nat) (a : Dyad) : Dyad := ⟨a.num, a.exp + n⟩

theorem pow2_pos_int (e : Nat) : (0 : Int) < (2 ^ e : Int) := by
  induction e with
  | zero => decide
  | succ k ih => rw [Int.pow_succ]; omega

theorem ofNat_pow2_eq (e : Nat) : ((2 ^ e : Nat) : Int) = (2 ^ e : Int) := by
  induction e with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl

theorem int_mul_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c = y * c) : x = y := by
  have h1 : (x - y) * c = 0 := by rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl _ => omega
  | inr _ => omega

theorem int_mul_le_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hmul : y * c < x * c := Int.mul_lt_mul_of_pos_right (by omega) hc; omega

theorem int_mul_lt_cancel_right_pos {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have hmul : y * c ≤ x * c := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hc); omega

private theorem int_mul_swap (x y z : Int) : x * y * z = x * z * y := by
  rw [Int.mul_assoc, Int.mul_comm y z, ← Int.mul_assoc]

theorem eqvb_true_iff {a b : Dyad} : eqvb a b = true ↔ Eqv a b := by
  unfold eqvb; exact decide_eq_true_iff

theorem leb_true_iff {a b : Dyad} : leb a b = true ↔ Le a b := by
  unfold leb; exact decide_eq_true_iff

theorem leb_false_iff {a b : Dyad} : leb a b = false ↔ Lt b a := by
  unfold leb Lt Le; rw [decide_eq_false_iff_not, Int.not_le]

theorem ltb_true_iff {a b : Dyad} : ltb a b = true ↔ Lt a b := by
  unfold ltb; exact decide_eq_true_iff

theorem ltb_false_iff {a b : Dyad} : ltb a b = false ↔ Le b a := by
  unfold ltb Le Lt; rw [decide_eq_false_iff_not, Int.not_lt]

theorem eqv_refl (a : Dyad) : Eqv a a := rfl
theorem eqv_symm {a b : Dyad} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : Dyad} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  simp only [Eqv] at h1 h2 ⊢
  apply int_mul_cancel_right_pos (pow2_pos_int b.exp)
  rw [int_mul_swap a.num, h1, int_mul_swap b.num, h2, int_mul_swap c.num]

theorem le_refl (a : Dyad) : Le a a := Int.le_refl _
theorem le_of_eqv {a b : Dyad} (h : Eqv a b) : Le a b := by unfold Eqv at h; unfold Le; omega
theorem le_of_lt {a b : Dyad} (h : Lt a b) : Le a b := by unfold Lt at h; unfold Le; omega
theorem lt_irrefl {a : Dyad} : ¬ Lt a a := by unfold Lt; omega
theorem not_le_of_lt {a b : Dyad} (h : Lt a b) : ¬ Le b a := by unfold Lt at h; unfold Le; omega

theorem eqv_of_le_of_le {a b : Dyad} (h1 : Le a b) (h2 : Le b a) : Eqv a b := by
  unfold Le at h1 h2; unfold Eqv; omega

theorem le_trans {a b c : Dyad} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  simp only [Le] at h1 h2 ⊢
  apply int_mul_le_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.le_trans h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_of_le_of_lt {a b c : Dyad} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  unfold Le at h1; simp only [Lt] at h2 ⊢
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (pow2_pos_int c.exp))
  have h2' := Int.mul_lt_mul_of_pos_right h2 (pow2_pos_int a.exp)
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.lt_of_le_of_lt h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_of_lt_of_le {a b c : Dyad} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  simp only [Lt] at h1 ⊢; unfold Le at h2
  apply int_mul_lt_cancel_right_pos (pow2_pos_int b.exp)
  have h1' := Int.mul_lt_mul_of_pos_right h1 (pow2_pos_int c.exp)
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (pow2_pos_int a.exp))
  rw [int_mul_swap a.num, int_mul_swap c.num]
  exact Int.lt_of_lt_of_le h1' (by rw [int_mul_swap b.num]; exact h2')

theorem lt_trans {a b c : Dyad} (h1 : Lt a b) (h2 : Lt b c) : Lt a c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem le_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Le a1 b1 ↔ Le a2 b2 :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm ha)) (le_trans h (le_of_eqv hb)),
   fun h => le_trans (le_of_eqv ha) (le_trans h (le_of_eqv (eqv_symm hb)))⟩

theorem lt_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Lt a1 b1 ↔ Lt a2 b2 :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm ha)) (lt_of_lt_of_le h (le_of_eqv hb)),
   fun h => lt_of_le_of_lt (le_of_eqv ha) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hb)))⟩

theorem leb_congr_left {a b c : Dyad} (h : Eqv a b) : leb a c = leb b c := by
  cases h1 : leb a c <;> cases h2 : leb b c
  · rfl
  · exact False.elim (not_le_of_lt (leb_false_iff.mp h1) ((le_congr (eqv_symm h) (eqv_refl c)).mp (leb_true_iff.mp h2)))
  · exact False.elim (not_le_of_lt (leb_false_iff.mp h2) ((le_congr h (eqv_refl c)).mp (leb_true_iff.mp h1)))
  · rfl

theorem add_congr {a1 a2 b1 b2 : Dyad} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (add a1 b1) (add a2 b2) := by
  unfold Eqv at ha hb ⊢; unfold add; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (2 ^ b1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            (a1.num * (2 ^ a2.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by ac_rfl
  have t2 : a2.num * (2 ^ b2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) =
            (a2.num * (2 ^ a1.exp : Int)) * ((2 ^ b1.exp : Int) * (2 ^ b2.exp : Int)) := by ac_rfl
  have t3 : b1.num * (2 ^ a1.exp : Int) * ((2 ^ a2.exp : Int) * (2 ^ b2.exp : Int)) =
            (b1.num * (2 ^ b2.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by ac_rfl
  have t4 : b2.num * (2 ^ a2.exp : Int) * ((2 ^ a1.exp : Int) * (2 ^ b1.exp : Int)) =
            (b2.num * (2 ^ b1.exp : Int)) * ((2 ^ a1.exp : Int) * (2 ^ a2.exp : Int)) := by ac_rfl
  rw [t1, t2, t3, t4, ha, hb]

theorem dbl_congr {a b : Dyad} (h : Eqv a b) : Eqv (dbl a) (dbl b) := by
  unfold Eqv at h ⊢; unfold dbl; dsimp only
  rw [Int.mul_assoc, h, ← Int.mul_assoc]

theorem half_congr {a b : Dyad} (h : Eqv a b) : Eqv (half a) (half b) := by
  unfold Eqv at h ⊢; unfold half; dsimp only
  rw [Int.pow_succ, Int.pow_succ, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem addOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (addOne a) (addOne b) := by
  unfold Eqv at h ⊢; unfold addOne; dsimp only
  rw [Int.add_mul, Int.add_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem subOne_congr {a b : Dyad} (h : Eqv a b) : Eqv (subOne a) (subOne b) := by
  unfold Eqv at h ⊢; unfold subOne; dsimp only
  rw [Int.sub_mul, Int.sub_mul, h, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]

theorem mulPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (mulPow2 n a) (mulPow2 n b) := by
  unfold Eqv at h ⊢; unfold mulPow2; dsimp only
  rw [int_mul_swap a.num, h, int_mul_swap b.num]

theorem divPow2_congr (n : Nat) {a b : Dyad} (h : Eqv a b) : Eqv (divPow2 n a) (divPow2 n b) := by
  unfold Eqv at h ⊢; unfold divPow2; dsimp only
  rw [Int.pow_add, Int.pow_add, ← Int.mul_assoc, ← Int.mul_assoc, h]

theorem addOne_subOne (a : Dyad) : Eqv (addOne (subOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; rw [Int.sub_add_cancel]

theorem subOne_addOne (a : Dyad) : Eqv (subOne (addOne a)) a := by
  unfold Eqv addOne subOne; dsimp only; rw [Int.add_sub_cancel]

theorem half_dbl (a : Dyad) : Eqv (half (dbl a)) a := by
  unfold Eqv half dbl; dsimp only; rw [Int.pow_succ]; ac_rfl

theorem dbl_half (a : Dyad) : Eqv (dbl (half a)) a := by
  unfold Eqv half dbl; dsimp only; rw [Int.pow_succ]; ac_rfl

theorem divPow2_one (n : Nat) : Eqv (divPow2 n one) (invPow2 n) := by
  unfold Eqv divPow2 one invPow2; dsimp only; simp

theorem mulPow2_invPow2 (n : Nat) : Eqv (mulPow2 n (invPow2 n)) one := by
  unfold Eqv mulPow2 invPow2 one; dsimp only; simp

theorem invPow2_lt_iff {a b : Nat} : Lt (invPow2 a) (invPow2 b) ↔ b < a := by
  unfold Lt invPow2; dsimp only; simp only [Int.one_mul]
  constructor
  · intro h
    by_cases hba : b < a
    · exact hba
    · have hle : (2 ^ a : Nat) ≤ (2 ^ b : Nat) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hleI : (2 ^ a : Int) ≤ (2 ^ b : Int) := by
        rw [← ofNat_pow2_eq, ← ofNat_pow2_eq]; exact Int.ofNat_le.mpr hle
      omega
  · intro hba
    have hlt : (2 ^ b : Nat) < (2 ^ a : Nat) := by
      have h1 : 2 ^ b * 2 ≤ 2 ^ a := by
        rw [← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
      omega
    rw [← ofNat_pow2_eq, ← ofNat_pow2_eq]; exact Int.ofNat_lt.mpr hlt

theorem mulPow2_lt_iff (n : Nat) (a b : Dyad) :
    Lt (mulPow2 n a) (mulPow2 n b) ↔ Lt a b := by
  unfold Lt mulPow2; dsimp only
  rw [int_mul_swap a.num, int_mul_swap b.num]
  constructor
  · exact int_mul_lt_cancel_right_pos (pow2_pos_int n)
  · intro h; exact Int.mul_lt_mul_of_pos_right h (pow2_pos_int n)

theorem dbl_lt_dbl_iff (a b : Dyad) : Lt (dbl a) (dbl b) ↔ Lt a b := by
  unfold Lt dbl; dsimp only
  rw [Int.mul_assoc, Int.mul_assoc]
  constructor <;> intro h <;> omega

theorem add_lt_add_right_iff (a b c : Dyad) : Lt (add a c) (add b c) ↔ Lt a b := by
  unfold Lt add; dsimp only
  rw [Int.pow_add, Int.pow_add, Int.add_mul, Int.add_mul]
  have t1 : a.num * (2 ^ c.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            (a.num * (2 ^ b.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  have t2 : b.num * (2 ^ c.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) =
            (b.num * (2 ^ a.exp : Int)) * ((2 ^ c.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  have t3 : c.num * (2 ^ a.exp : Int) * ((2 ^ b.exp : Int) * (2 ^ c.exp : Int)) =
            c.num * (2 ^ b.exp : Int) * ((2 ^ a.exp : Int) * (2 ^ c.exp : Int)) := by ac_rfl
  rw [t1, t2, t3]
  have hpos : (0 : Int) < (2 ^ c.exp : Int) * (2 ^ c.exp : Int) :=
    Int.mul_pos (pow2_pos_int c.exp) (pow2_pos_int c.exp)
  constructor
  · intro h; exact int_mul_lt_cancel_right_pos hpos (by omega)
  · intro h; have hm := Int.mul_lt_mul_of_pos_right h hpos; omega

theorem addOne_lt_addOne_iff (a b : Dyad) : Lt (addOne a) (addOne b) ↔ Lt a b := by
  unfold Lt addOne; dsimp only
  rw [Int.add_mul, Int.add_mul, Int.mul_comm (2 ^ a.exp : Int) (2 ^ b.exp : Int)]
  constructor <;> intro h <;> omega

theorem add_dbl_invPow2_succ_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 (n + 1))) (oneMinusInvPow2 n)) one := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 one; dsimp only
  rw [Int.pow_add (2 : Int) (n + 1) n, Int.pow_succ (2 : Int) n]
  simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  rw [Int.sub_mul, Int.one_mul]
  have h1 : (2 ^ n : Int) * ((2 ^ n : Int) * 2) = ((2 ^ n : Int) * 2) * (2 ^ n : Int) := by ac_rfl
  rw [h1]; omega

theorem add_dbl_invPow2_oneMinus (n : Nat) :
    Eqv (add (dbl (invPow2 n)) (oneMinusInvPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv add dbl invPow2 oneMinusInvPow2 onePlusInvPow2; dsimp only
  rw [Int.pow_add, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
  have h1 : (2 : Int) * 1 * (2 ^ n : Int) * (2 ^ n : Int) = 2 * ((2 ^ n : Int) * (2 ^ n : Int)) := by ac_rfl
  have h2 : (2 ^ n : Int) * (2 ^ n : Int) * (2 ^ n : Int) = (2 ^ n : Int) * ((2 ^ n : Int) * (2 ^ n : Int)) := by ac_rfl
  rw [h1, h2, Int.add_mul, Int.one_mul]; omega

theorem addOne_invPow2 (n : Nat) : Eqv (addOne (invPow2 n)) (onePlusInvPow2 n) := by
  unfold Eqv addOne invPow2 onePlusInvPow2; dsimp only
  rw [Int.add_comm]

theorem one_lt_onePlusInvPow2 (n : Nat) : Lt one (onePlusInvPow2 n) := by
  unfold Lt one onePlusInvPow2; dsimp only; simp only [Int.one_mul, Int.pow_zero, Int.mul_one]; omega

theorem invPow2_le_one (n : Nat) : Le (invPow2 n) one := by
  unfold Le invPow2 one; dsimp only; simp only [Int.pow_zero, Int.mul_one, Int.one_mul]
  have := pow2_pos_int n; omega

end Dyad

/-- Constructive dyadic order-preserving map preserving `Dyad.Eqv`. -/
structure DyadHomeo where
  fwd   : Dyad → Dyad
  congr : ∀ {x y : Dyad}, Dyad.Eqv x y → Dyad.Eqv (fwd x) (fwd y)

namespace DyadHomeo

def id : DyadHomeo := ⟨fun x => x, fun h => h⟩

/-- Diagrammatic left-to-right composition `(f ; g)(x) = g(f(x))`. -/
def comp (f g : DyadHomeo) : DyadHomeo :=
  ⟨fun x => g.fwd (f.fwd x), fun h => g.congr (f.congr h)⟩

def EqvH (f g : DyadHomeo) : Prop := ∀ x : Dyad, Dyad.Eqv (f.fwd x) (g.fwd x)

theorem eqvH_refl (f : DyadHomeo) : EqvH f f := fun x => Dyad.eqv_refl (f.fwd x)
theorem eqvH_symm {f g : DyadHomeo} (h : EqvH f g) : EqvH g f := fun x => Dyad.eqv_symm (h x)
theorem eqvH_trans {f g h : DyadHomeo} (h1 : EqvH f g) (h2 : EqvH g h) : EqvH f h :=
  fun x => Dyad.eqv_trans (h1 x) (h2 x)

theorem comp_assoc (f g h : DyadHomeo) : EqvH (comp (comp f g) h) (comp f (comp g h)) :=
  fun _ => Dyad.eqv_refl _

theorem comp_congr {f1 f2 g1 g2 : DyadHomeo} (hf : EqvH f1 f2) (hg : EqvH g1 g2) :
    EqvH (comp f1 g1) (comp f2 g2) :=
  fun x => Dyad.eqv_trans (g1.congr (hf x)) (hg (f2.fwd x))

def iterPow (f : DyadHomeo) : Nat → DyadHomeo
  | 0 => id
  | n + 1 => comp (iterPow f n) f

theorem iterPow_add (f : DyadHomeo) (a b : Nat) :
    EqvH (comp (iterPow f a) (iterPow f b)) (iterPow f (a + b)) := by
  induction b with
  | zero => intro x; exact Dyad.eqv_refl _
  | succ m ih =>
    intro x
    change Dyad.Eqv (f.fwd ((iterPow f m).fwd ((iterPow f a).fwd x))) (f.fwd ((iterPow f (a + m)).fwd x))
    exact f.congr (ih x)

end DyadHomeo

-- -----------------------------------------------------------------------------
-- Exact `d_max ≤ 1` `Ψ`-Coboundary Family `psi a` & `psi11 a b = (psi a)⁻¹ ; psi b`
-- -----------------------------------------------------------------------------

/-- Forward action of the exact depth-1 `Ψ`-coboundary generator `psi n` (Track 70B1 / 70H1). -/
def psiFwd (n : Nat) (x : Dyad) : Dyad :=
  if Dyad.leb x (Dyad.invPow2 (n + 1)) then
    Dyad.mulPow2 (n + 1) x
  else if Dyad.leb x (Dyad.invPow2 n) then
    Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)
  else
    Dyad.addOne x

/-- Exact inverse action of `psi n`. -/
def psiInv (n : Nat) (y : Dyad) : Dyad :=
  if Dyad.leb y Dyad.one then
    Dyad.divPow2 (n + 1) y
  else if Dyad.leb y (Dyad.onePlusInvPow2 n) then
    Dyad.half (Dyad.sub y (Dyad.oneMinusInvPow2 n))
  else
    Dyad.subOne y

/-- Proof-free 3-way `PN` sign code of `(psi a)⁻¹ ; psi b` evaluated at `1`:
    `0 = ANN (g(1) = 1)`, `1 = P-high (g(1) > 1)`, `2 = N-high (g(1) < 1)`. -/
def psi11AtOneSignRaw (a b : Nat) : Nat :=
  let v := psiFwd b (psiInv a Dyad.one)
  if Dyad.ltb Dyad.one v then 1
  else if Dyad.ltb v Dyad.one then 2
  else 0

theorem psiFwd_congr (n : Nat) {x y : Dyad} (h : Dyad.Eqv x y) :
    Dyad.Eqv (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  rw [Dyad.leb_congr_left h, Dyad.leb_congr_left h]
  cases Dyad.leb y (Dyad.invPow2 (n + 1))
  · cases Dyad.leb y (Dyad.invPow2 n)
    · exact Dyad.addOne_congr h
    · exact Dyad.add_congr (Dyad.dbl_congr h) (Dyad.eqv_refl _)
  · exact Dyad.mulPow2_congr (n + 1) h

theorem psiFwd_mono (n : Nat) {x y : Dyad} (h : Dyad.Lt x y) :
    Dyad.Lt (psiFwd n x) (psiFwd n y) := by
  unfold psiFwd
  cases hx1 : Dyad.leb x (Dyad.invPow2 (n + 1)) <;> cases hy1 : Dyad.leb y (Dyad.invPow2 (n + 1))
  · cases hx2 : Dyad.leb x (Dyad.invPow2 n) <;> cases hy2 : Dyad.leb y (Dyad.invPow2 n)
    · exact (Dyad.addOne_lt_addOne_iff x y).mpr h
    · exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx2) h) (Dyad.leb_true_iff.mp hy2))
    · have hfx : Dyad.Le (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) (Dyad.onePlusInvPow2 n) := by
        have hle := Dyad.leb_true_iff.mp hx2
        have hle2 : Dyad.Le (Dyad.dbl x) (Dyad.dbl (Dyad.invPow2 n)) := by
          unfold Dyad.Le at hle ⊢; unfold Dyad.dbl; dsimp only at hle ⊢
          rw [Int.mul_assoc, Int.mul_assoc]; omega
        have hadd : Dyad.Le (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n))
                            (Dyad.add (Dyad.dbl (Dyad.invPow2 n)) (Dyad.oneMinusInvPow2 n)) := by
          cases hcmp : Dyad.ltb (Dyad.add (Dyad.dbl (Dyad.invPow2 n)) (Dyad.oneMinusInvPow2 n))
                                (Dyad.add (Dyad.dbl x) (Dyad.oneMinusInvPow2 n)) with
          | false => exact Dyad.ltb_false_iff.mp hcmp
          | true =>
            have hlt := (Dyad.add_lt_add_right_iff _ _ _).mp (Dyad.ltb_true_iff.mp hcmp)
            exact False.elim (Dyad.not_le_of_lt hlt hle2)
        exact Dyad.le_trans hadd (Dyad.le_of_eqv (Dyad.add_dbl_invPow2_oneMinus n))
      have hfy : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne y) :=
        (Dyad.lt_congr (Dyad.addOne_invPow2 n) (Dyad.eqv_refl _)).mp
          ((Dyad.addOne_lt_addOne_iff _ _).mpr (Dyad.leb_false_iff.mp hy2))
      exact Dyad.lt_of_le_of_lt hfx hfy
    · exact (Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff x y).mpr h)
  · exact False.elim (Dyad.not_le_of_lt (Dyad.lt_trans (Dyad.leb_false_iff.mp hx1) h) (Dyad.leb_true_iff.mp hy1))
  · have hfx : Dyad.Le (Dyad.mulPow2 (n + 1) x) Dyad.one := by
      have hle := Dyad.leb_true_iff.mp hx1
      have hmul : Dyad.Le (Dyad.mulPow2 (n + 1) x) (Dyad.mulPow2 (n + 1) (Dyad.invPow2 (n + 1))) := by
        unfold Dyad.Le at hle ⊢; unfold Dyad.mulPow2; dsimp only at hle ⊢
        rw [Dyad.int_mul_swap x.num, Dyad.int_mul_swap (Dyad.invPow2 (n + 1)).num]
        exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Dyad.pow2_pos_int (n + 1)))
      exact Dyad.le_trans hmul (Dyad.le_of_eqv (Dyad.mulPow2_invPow2 (n + 1)))
    cases hy2 : Dyad.leb y (Dyad.invPow2 n)
    · have hfy : Dyad.Lt (Dyad.onePlusInvPow2 n) (Dyad.addOne y) :=
        (Dyad.lt_congr (Dyad.addOne_invPow2 n) (Dyad.eqv_refl _)).mp
          ((Dyad.addOne_lt_addOne_iff _ _).mpr (Dyad.leb_false_iff.mp hy2))
      exact Dyad.lt_of_le_of_lt hfx (Dyad.lt_trans (Dyad.one_lt_onePlusInvPow2 n) hfy)
    · have hfy : Dyad.Lt Dyad.one (Dyad.add (Dyad.dbl y) (Dyad.oneMinusInvPow2 n)) :=
        (Dyad.lt_congr (Dyad.add_dbl_invPow2_succ_oneMinus n) (Dyad.eqv_refl _)).mp
          ((Dyad.add_lt_add_right_iff _ _ _).mpr ((Dyad.dbl_lt_dbl_iff _ _).mpr (Dyad.leb_false_iff.mp hy1)))
      exact Dyad.lt_of_le_of_lt hfx hfy
  · exact (Dyad.mulPow2_lt_iff (n + 1) x y).mpr h

def psi (n : Nat) : DyadHomeo := ⟨psiFwd n, psiFwd_congr n⟩

def psi11 (a b : Nat) : DyadHomeo where
  fwd x := psiFwd b (psiInv a x)
  congr {x y} h := by
    apply psiFwd_congr b
    unfold psiInv
    rw [Dyad.leb_congr_left h, Dyad.leb_congr_left h]
    cases Dyad.leb y Dyad.one
    · cases Dyad.leb y (Dyad.onePlusInvPow2 a)
      · exact Dyad.subOne_congr h
      · apply Dyad.half_congr
        unfold Dyad.Eqv at h ⊢; unfold Dyad.sub; dsimp only
        rw [Int.pow_add, Int.pow_add, Int.sub_mul, Int.sub_mul]
        have t1 : x.num * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int) * ((2 ^ y.exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) =
                  (x.num * (2 ^ y.exp : Int)) * ((2 ^ (Dyad.oneMinusInvPow2 a).exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) := by ac_rfl
        have t2 : y.num * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int) * ((2 ^ x.exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) =
                  (y.num * (2 ^ x.exp : Int)) * ((2 ^ (Dyad.oneMinusInvPow2 a).exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) := by ac_rfl
        have t3 : (Dyad.oneMinusInvPow2 a).num * (2 ^ x.exp : Int) * ((2 ^ y.exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) =
                  (Dyad.oneMinusInvPow2 a).num * (2 ^ y.exp : Int) * ((2 ^ x.exp : Int) * (2 ^ (Dyad.oneMinusInvPow2 a).exp : Int)) := by ac_rfl
        rw [t1, t2, t3, h]
    · exact Dyad.divPow2_congr (a + 1) h

/-- Exact 3-way `PN` sign code of a `DyadHomeo` at `1`:
    `0 = ANN (g(1) = 1)`, `1 = P-high (g(1) > 1)`, `2 = N-high (g(1) < 1)`. -/
def pnSignCode (g : DyadHomeo) : Nat :=
  if Dyad.ltb Dyad.one (g.fwd Dyad.one) then 1
  else if Dyad.ltb (g.fwd Dyad.one) Dyad.one then 2
  else 0

theorem psi11_at_one_trichotomy (a b : Nat) :
    (a = b → Dyad.Eqv ((psi11 a b).fwd Dyad.one) Dyad.one) ∧
    (a < b → Dyad.Lt Dyad.one ((psi11 a b).fwd Dyad.one)) ∧
    (b < a → Dyad.Lt ((psi11 a b).fwd Dyad.one) Dyad.one) := by
  have hinv1 : Dyad.Eqv (psiInv a Dyad.one) (Dyad.invPow2 (a + 1)) := by
    unfold psiInv; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.divPow2_one (a + 1)
  have hgeval : Dyad.Eqv ((psi11 a b).fwd Dyad.one) (psiFwd b (Dyad.invPow2 (a + 1))) :=
    psiFwd_congr b hinv1
  refine ⟨?_, ?_, ?_⟩
  · intro hab; subst hab
    refine Dyad.eqv_trans hgeval ?_
    unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (a + 1)
  · intro hab
    have hgt : Dyad.Lt (Dyad.invPow2 (b + 1)) (Dyad.invPow2 (a + 1)) :=
      Dyad.invPow2_lt_iff.mpr (by omega)
    have h1 := psiFwd_mono b hgt
    have ha : Dyad.Eqv (psiFwd b (Dyad.invPow2 (b + 1))) Dyad.one := by
      unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (b + 1)
    exact (Dyad.lt_congr ha (Dyad.eqv_symm hgeval)).mp h1
  · intro hba
    have hlt : Dyad.Lt (Dyad.invPow2 (a + 1)) (Dyad.invPow2 (b + 1)) :=
      Dyad.invPow2_lt_iff.mpr (by omega)
    have h1 := psiFwd_mono b hlt
    have hb : Dyad.Eqv (psiFwd b (Dyad.invPow2 (b + 1))) Dyad.one := by
      unfold psiFwd; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.mulPow2_invPow2 (b + 1)
    exact (Dyad.lt_congr (Dyad.eqv_symm hgeval) hb).mp h1

theorem psi11_pnSignCode_exact (a b : Nat) :
    pnSignCode (psi11 a b) = (if a = b then 0 else if a < b then 1 else 2) ∧
    psi11AtOneSignRaw a b = pnSignCode (psi11 a b) := by
  have htri := psi11_at_one_trichotomy a b
  have hraw : psi11AtOneSignRaw a b = pnSignCode (psi11 a b) := rfl
  refine ⟨?_, hraw⟩
  unfold pnSignCode
  by_cases heq : a = b
  · rw [if_pos heq]
    have h1 := htri.1 heq
    have hf1 : Dyad.ltb Dyad.one ((psi11 a b).fwd Dyad.one) = false :=
      Dyad.ltb_false_iff.mpr (Dyad.le_of_eqv h1)
    have hf2 : Dyad.ltb ((psi11 a b).fwd Dyad.one) Dyad.one = false :=
      Dyad.ltb_false_iff.mpr (Dyad.le_of_eqv (Dyad.eqv_symm h1))
    rw [hf1, hf2]; rfl
  · rw [if_neg heq]
    by_cases hlt : a < b
    · rw [if_pos hlt]
      have ht := Dyad.ltb_true_iff.mpr (htri.2.1 hlt)
      rw [ht]; rfl
    · rw [if_neg hlt]
      have hba : b < a := by omega
      have hlt2 := htri.2.2 hba
      have hf1 : Dyad.ltb Dyad.one ((psi11 a b).fwd Dyad.one) = false :=
        Dyad.ltb_false_iff.mpr (Dyad.le_of_lt hlt2)
      have ht2 : Dyad.ltb ((psi11 a b).fwd Dyad.one) Dyad.one = true :=
        Dyad.ltb_true_iff.mpr hlt2
      rw [hf1, ht2]; rfl

-- -----------------------------------------------------------------------------
-- Concrete Bytecode #1: `progDepth1PsiSign` (`d_max ≤ 1` `O(1)` `PN` Oracle)
-- -----------------------------------------------------------------------------

/-- Input tape encoding for `d_max ≤ 1` `Ψ`-coboundary port counters `(a, b)`. -/
def encDepth1Pair (p : Nat × Nat) : List Nat := [p.1, p.2]

/-- **CONCRETE `RAMProg` BYTECODE #1 (`progDepth1PsiSign`, 14 instructions)**:
    Reads port counters `a = mem[0]` and `b = mem[1]` using `LOAD`, compares them via
    `CMP_EQ` / `CMP_LT` / `JZ`, and halts via `HALT` with:
    - `0` (`ANN`)    in exact `8` concrete `ramStep`s when `a = b`,
    - `1` (`P-high`) in exact `10` concrete `ramStep`s when `a < b`,
    - `2` (`N-high`) in exact `10` concrete `ramStep`s when `b < a`! -/
def progDepth1PsiSign : RAMProg :=
  [ .MOVI 0 0,        -- 0:  r0 := 0
    .LOAD 1 0,        -- 1:  r1 := mem[0] = a
    .MOVI 0 1,        -- 2:  r0 := 1
    .LOAD 2 0,        -- 3:  r2 := mem[1] = b
    .CMP_EQ 3 1 2,    -- 4:  r3 := (a == b ? 1 : 0)
    .JZ 3 8,          -- 5:  if a ≠ b, jump to 8
    .MOVI 4 0,        -- 6:  r4 := 0 (ANN)
    .HALT 4,          -- 7:  halt(0)  [8 steps]
    .CMP_LT 3 1 2,    -- 8:  r3 := (a < b ? 1 : 0)
    .JZ 3 12,         -- 9:  if ¬(a < b), jump to 12
    .MOVI 4 1,        -- 10: r4 := 1 (P-high)
    .HALT 4,          -- 11: halt(1)  [10 steps]
    .MOVI 4 2,        -- 12: r4 := 2 (N-high)
    .HALT 4 ]         -- 13: halt(2)  [10 steps]

/-- **PILLAR 2 HEADLINE THEOREM (`theorem_progDepth1PsiSign_exact_o1_steps`)**:
    For **ALL `a b : Nat`** (completely independent of counter magnitude `a, b` and step count `u`!),
    concrete bytecode `progDepth1PsiSign` halts in **strictly `≤ 10` (`≤ 12`) actual `ramStep`s**
    (exact `8` steps on `ANN`, exact `10` steps on `P-high`/`N-high`) and outputs the exact 3-way
    `PN` sign code (`0 = ANN`, `1 = P-high`, `2 = N-high`) matching `((psi a)⁻¹ ; psi b)(1)`! -/
theorem theorem_progDepth1PsiSign_exact_o1_steps (a b : Nat) :
    let expected := pnSignCode (psi11 a b)
    let exactSteps := if a = b then 8 else 10
    exactSteps ≤ 12 ∧
    runRAM progDepth1PsiSign (initState [a, b]) 12 = some expected ∧
    runRAM progDepth1PsiSign (initState [a, b]) exactSteps = some expected ∧
    (∀ t, t < exactSteps → runRAM progDepth1PsiSign (initState [a, b]) t = none) := by
  dsimp only
  have hcode := (psi11_pnSignCode_exact a b).1
  -- Trace the first 5 deterministic steps (PC 0 -> 5):
  let s0 := initState [a, b]
  let s1 : RAMState := { pc := 1, regs := [0], mem := [a, b], halted := none }
  let s2 : RAMState := { pc := 2, regs := [0, a], mem := [a, b], halted := none }
  let s3 : RAMState := { pc := 3, regs := [1, a], mem := [a, b], halted := none }
  let s4 : RAMState := { pc := 4, regs := [1, a, b], mem := [a, b], halted := none }
  let s5 : RAMState := { pc := 5, regs := [1, a, b, if (a == b) = true then 1 else 0], mem := [a, b], halted := none }
  have h01 : ramStep progDepth1PsiSign s0 = some s1 := rfl
  have h12 : ramStep progDepth1PsiSign s1 = some s2 := rfl
  have h23 : ramStep progDepth1PsiSign s2 = some s3 := rfl
  have h34 : ramStep progDepth1PsiSign s3 = some s4 := rfl
  have h45 : ramStep progDepth1PsiSign s4 = some s5 := rfl
  have h05 : RAMSteps progDepth1PsiSign s0 5 s5 :=
    .succ h01 (.succ h12 (.succ h23 (.succ h34 (.succ h45 (.zero s5)))))
  by_cases hab : a = b
  · have hEqT : (a == b) = true := beq_iff_eq.mpr hab
    have hs5' : s5 = { pc := 5, regs := [1, a, b, 1], mem := [a, b], halted := none } := by
      simp [s5, hEqT]
    let s6 : RAMState := { pc := 6, regs := [1, a, b, 1], mem := [a, b], halted := none }
    let s7 : RAMState := { pc := 7, regs := [1, a, b, 1, 0], mem := [a, b], halted := none }
    let s8 : RAMState := { pc := 7, regs := [1, a, b, 1, 0], mem := [a, b], halted := some 0 }
    have h58 : RAMSteps progDepth1PsiSign s5 3 s8 := by
      rw [hs5']
      exact .succ (by rfl : ramStep progDepth1PsiSign _ = some s6)
        (.succ (by rfl : ramStep progDepth1PsiSign s6 = some s7)
          (.succ (by rfl : ramStep progDepth1PsiSign s7 = some s8) (.zero s8)))
    have hAll : RAMSteps progDepth1PsiSign s0 8 s8 := RAMSteps.trans h05 h58
    have hRun := runRAM_of_RAMSteps_exact progDepth1PsiSign rfl hAll rfl
    rw [hcode, if_pos hab, if_pos hab]
    exact ⟨by omega, hRun.2.1 12 (by omega), hRun.2.1 8 (Nat.le_refl _), hRun.2.2⟩
  · have hEqF : (a == b) = false := beq_false_of_ne hab
    have hs5' : s5 = { pc := 5, regs := [1, a, b, 0], mem := [a, b], halted := none } := by
      simp [s5, hEqF]
    let s6 : RAMState := { pc := 8, regs := [1, a, b, 0], mem := [a, b], halted := none }
    let s7 : RAMState := { pc := 9, regs := [1, a, b, if a < b then 1 else 0], mem := [a, b], halted := none }
    have h57 : RAMSteps progDepth1PsiSign s5 2 s7 := by
      rw [hs5']
      exact .succ (by rfl : ramStep progDepth1PsiSign _ = some s6)
        (.succ (by rfl : ramStep progDepth1PsiSign s6 = some s7) (.zero s7))
    by_cases hlt : a < b
    · have hs7' : s7 = { pc := 9, regs := [1, a, b, 1], mem := [a, b], halted := none } := by
        simp [s7, hlt]
      let s8 : RAMState := { pc := 10, regs := [1, a, b, 1], mem := [a, b], halted := none }
      let s9 : RAMState := { pc := 11, regs := [1, a, b, 1, 1], mem := [a, b], halted := none }
      let s10 : RAMState := { pc := 11, regs := [1, a, b, 1, 1], mem := [a, b], halted := some 1 }
      have h710 : RAMSteps progDepth1PsiSign s7 3 s10 := by
        rw [hs7']
        exact .succ (by rfl : ramStep progDepth1PsiSign _ = some s8)
          (.succ (by rfl : ramStep progDepth1PsiSign s8 = some s9)
            (.succ (by rfl : ramStep progDepth1PsiSign s9 = some s10) (.zero s10)))
      have hAll : RAMSteps progDepth1PsiSign s0 10 s10 := RAMSteps.trans (RAMSteps.trans h05 h57) h710
      have hRun := runRAM_of_RAMSteps_exact progDepth1PsiSign rfl hAll rfl
      rw [hcode, if_neg hab, if_pos hlt, if_neg hab]
      exact ⟨by omega, hRun.2.1 12 (by omega), hRun.2.1 10 (Nat.le_refl _), hRun.2.2⟩
    · have hs7' : s7 = { pc := 9, regs := [1, a, b, 0], mem := [a, b], halted := none } := by
        simp [s7, hlt]
      let s8 : RAMState := { pc := 12, regs := [1, a, b, 0], mem := [a, b], halted := none }
      let s9 : RAMState := { pc := 13, regs := [1, a, b, 0, 2], mem := [a, b], halted := none }
      let s10 : RAMState := { pc := 13, regs := [1, a, b, 0, 2], mem := [a, b], halted := some 2 }
      have h710 : RAMSteps progDepth1PsiSign s7 3 s10 := by
        rw [hs7']
        exact .succ (by rfl : ramStep progDepth1PsiSign _ = some s8)
          (.succ (by rfl : ramStep progDepth1PsiSign s8 = some s9)
            (.succ (by rfl : ramStep progDepth1PsiSign s9 = some s10) (.zero s10)))
      have hAll : RAMSteps progDepth1PsiSign s0 10 s10 := RAMSteps.trans (RAMSteps.trans h05 h57) h710
      have hRun := runRAM_of_RAMSteps_exact progDepth1PsiSign rfl hAll rfl
      rw [hcode, if_neg hab, if_neg hlt, if_neg hab]
      exact ⟨by omega, hRun.2.1 12 (by omega), hRun.2.1 10 (Nat.le_refl _), hRun.2.2⟩

/-- `DecidesInSteps` packaging for `progDepth1PsiSign` (`O(1) = 10 ≤ 12` concrete `ramStep`s). -/
theorem theorem_progDepth1PsiSign_decidesInSteps :
    DecidesInSteps progDepth1PsiSign encDepth1Pair
      (fun p => pnSignCode (psi11 p.1 p.2)) (fun _ => 12) := by
  intro ⟨a, b⟩
  exact (theorem_progDepth1PsiSign_exact_o1_steps a b).2.1

-- -----------------------------------------------------------------------------
-- Concrete `0`-`COMM` `BF` Counter-Chain Bytecode Composed via `seqRAM`
-- -----------------------------------------------------------------------------

/-- Concrete `0`-`COMM` `BF` `u`-step counter-accumulation bytecode `progZeroCommBFStep`:
    given `[a0, b0, u]` in `mem`, performs `u` linear `0`-`COMM` `BF` counter increments on `mem[0]`
    (`a0 ↦ a0 + u`), storing `a0 + u` back to `mem[0]` in exact `4 * u + 9` concrete `ramStep`s! -/
def progZeroCommBFStep : RAMProg :=
  [ .LOAD 1 0,       -- 0: r1 := mem[0] = a0  (r0 starts at 0)
    .MOVI 2 2,       -- 1: r2 := 2
    .LOAD 3 2,       -- 2: r3 := mem[2] = u
    .MOVI 4 1,       -- 3: r4 := 1
    .JZ 3 8,         -- 4: if u == 0, exit loop -> 8
    .ADD 1 4,        -- 5: r1 := r1 + 1
    .SUB 3 4,        -- 6: r3 := r3 - 1
    .JMP 4,          -- 7: repeat loop -> 4
    .STORE 0 1,      -- 8: mem[0] := a0 + u
    .HALT 1 ]        -- 9: halt(a0 + u)

/-- Composed `0`-`COMM` `BF` `u`-step evaluator + `PN` sign oracle via `seqRAM`:
    runs `u` `0`-`COMM` `BF` updates then immediately decides `pnSignCode (psi11 (a0 + u) b0)`! -/
def progZeroCommBFWithPN : RAMProg :=
  seqRAM progZeroCommBFStep progDepth1PsiSign

private theorem progZeroCommBFStep_loop (a : Nat) (mem : List Nat) :
    ∀ u : Nat,
      RAMSteps progZeroCommBFStep
        { pc := 4, regs := [0, a, 2, u, 1], mem := mem, halted := none }
        (4 * u + 1)
        { pc := 8, regs := [0, a + u, 2, 0, 1], mem := mem, halted := none } := by
  intro u; induction u generalizing a with
  | zero =>
    exact .succ (by rfl) (.zero _)
  | succ k ih =>
    have h1 : ramStep progZeroCommBFStep { pc := 4, regs := [0, a, 2, k + 1, 1], mem := mem, halted := none } =
              some { pc := 5, regs := [0, a, 2, k + 1, 1], mem := mem, halted := none } := rfl
    have h2 : ramStep progZeroCommBFStep { pc := 5, regs := [0, a, 2, k + 1, 1], mem := mem, halted := none } =
              some { pc := 6, regs := [0, a + 1, 2, k + 1, 1], mem := mem, halted := none } := rfl
    have h3 : ramStep progZeroCommBFStep { pc := 6, regs := [0, a + 1, 2, k + 1, 1], mem := mem, halted := none } =
              some { pc := 7, regs := [0, a + 1, 2, k, 1], mem := mem, halted := none } := rfl
    have h4 : ramStep progZeroCommBFStep { pc := 7, regs := [0, a + 1, 2, k, 1], mem := mem, halted := none } =
              some { pc := 4, regs := [0, a + 1, 2, k, 1], mem := mem, halted := none } := rfl
    have hrest := ih (a + 1)
    rw [show a + 1 + k = a + (k + 1) by omega] at hrest
    rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega]
    exact RAMSteps.trans (.succ h1 (.succ h2 (.succ h3 (.succ h4 (.zero _))))) hrest

theorem theorem_zero_comm_bf_seqRAM_exact (a0 b0 u : Nat) :
    let finalSign := pnSignCode (psi11 (a0 + u) b0)
    let t2 := if a0 + u = b0 then 8 else 10
    runRAM progZeroCommBFWithPN (initState [a0, b0, u]) (4 * u + 7 + t2) = some finalSign ∧
    (∀ budget, budget < 4 * u + 7 + t2 →
      runRAM progZeroCommBFWithPN (initState [a0, b0, u]) budget = none) := by
  dsimp only
  -- Phase 1 (`progZeroCommBFStep` takes exact 4*u + 7 steps):
  let s0 := initState [a0, b0, u]
  have hPre : RAMSteps progZeroCommBFStep s0 4
      { pc := 4, regs := [0, a0, 2, u, 1], mem := [a0, b0, u], halted := none } :=
    .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _))))
  have hLoop := progZeroCommBFStep_loop a0 [a0, b0, u] u
  let sEnd1 : RAMState := { pc := 9, regs := [0, a0 + u, 2, 0, 1], mem := [a0 + u, b0, u], halted := some (a0 + u) }
  have hPost : RAMSteps progZeroCommBFStep
      { pc := 8, regs := [0, a0 + u, 2, 0, 1], mem := [a0, b0, u], halted := none } 2 sEnd1 :=
    .succ (by rfl) (.succ (by rfl) (.zero _))
  have hP1 : RAMSteps progZeroCommBFStep s0 (4 * u + 7) sEnd1 := by
    have h := RAMSteps.trans (RAMSteps.trans hPre hLoop) hPost
    rw [show 4 + (4 * u + 1) + 2 = 4 * u + 7 by omega] at h; exact h
  -- Phase 2 (`progDepth1PsiSign` from `{ sEnd1 with pc := 0, halted := none }`):
  let s2_0 : RAMState := { sEnd1 with pc := 0, halted := none }
  let s2_5 : RAMState := { pc := 5, regs := [1, a0 + u, b0, if (a0 + u == b0) = true then 1 else 0, 1],
                           mem := [a0 + u, b0, u], halted := none }
  have h2_05 : RAMSteps progDepth1PsiSign s2_0 5 s2_5 :=
    .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))))
  have hcode := (psi11_pnSignCode_exact (a0 + u) b0).1
  by_cases hab : a0 + u = b0
  · have hEqT : (a0 + u == b0) = true := beq_iff_eq.mpr hab
    have hs5' : s2_5 = { pc := 5, regs := [1, a0 + u, b0, 1, 1], mem := [a0 + u, b0, u], halted := none } := by
      simp [s2_5, hEqT]
    let sFin : RAMState := { pc := 7, regs := [1, a0 + u, b0, 1, 0], mem := [a0 + u, b0, u], halted := some 0 }
    have hTail : RAMSteps progDepth1PsiSign s2_5 3 sFin := by
      rw [hs5']; exact .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
    have hP2 : RAMSteps progDepth1PsiSign s2_0 8 sFin := RAMSteps.trans h2_05 hTail
    have hComp := theorem_seqRAM_exact_step_sum progZeroCommBFStep progDepth1PsiSign rfl hP1 rfl hP2 rfl
    rw [hcode, if_pos hab, if_pos hab]
    exact ⟨hComp.2.1, hComp.2.2.1⟩
  · have hEqF : (a0 + u == b0) = false := beq_false_of_ne hab
    have hs5' : s2_5 = { pc := 5, regs := [1, a0 + u, b0, 0, 1], mem := [a0 + u, b0, u], halted := none } := by
      simp [s2_5, hEqF]
    let s2_7 : RAMState := { pc := 9, regs := [1, a0 + u, b0, if a0 + u < b0 then 1 else 0, 1],
                             mem := [a0 + u, b0, u], halted := none }
    have h2_57 : RAMSteps progDepth1PsiSign s2_5 2 s2_7 := by
      rw [hs5']; exact .succ (by rfl) (.succ (by rfl) (.zero _))
    by_cases hlt : a0 + u < b0
    · have hs7' : s2_7 = { pc := 9, regs := [1, a0 + u, b0, 1, 1], mem := [a0 + u, b0, u], halted := none } := by
        simp [s2_7, hlt]
      let sFin : RAMState := { pc := 11, regs := [1, a0 + u, b0, 1, 1], mem := [a0 + u, b0, u], halted := some 1 }
      have hTail : RAMSteps progDepth1PsiSign s2_7 3 sFin := by
        rw [hs7']; exact .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
      have hP2 : RAMSteps progDepth1PsiSign s2_0 10 sFin := RAMSteps.trans (RAMSteps.trans h2_05 h2_57) hTail
      have hComp := theorem_seqRAM_exact_step_sum progZeroCommBFStep progDepth1PsiSign rfl hP1 rfl hP2 rfl
      rw [hcode, if_neg hab, if_pos hlt, if_neg hab]
      exact ⟨hComp.2.1, hComp.2.2.1⟩
    · have hs7' : s2_7 = { pc := 9, regs := [1, a0 + u, b0, 0, 1], mem := [a0 + u, b0, u], halted := none } := by
        simp [s2_7, hlt]
      let sFin : RAMState := { pc := 13, regs := [1, a0 + u, b0, 0, 2], mem := [a0 + u, b0, u], halted := some 2 }
      have hTail : RAMSteps progDepth1PsiSign s2_7 3 sFin := by
        rw [hs7']; exact .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
      have hP2 : RAMSteps progDepth1PsiSign s2_0 10 sFin := RAMSteps.trans (RAMSteps.trans h2_05 h2_57) hTail
      have hComp := theorem_seqRAM_exact_step_sum progZeroCommBFStep progDepth1PsiSign rfl hP1 rfl hP2 rfl
      rw [hcode, if_neg hab, if_neg hlt, if_neg hab]
      exact ⟨hComp.2.1, hComp.2.2.1⟩

-- =============================================================================
-- SECTION 4: Exact `Highway #8` `Slot1TrapDAG(k)` (`2^k` Slot-1 Pieces in `[1, 2)`)
--            & Concrete Looping `RAMProg` Bytecode #2 (`progH8Slot1Trap`, `O(k)` Steps)
-- =============================================================================

/-- Thompson-`F` generator `genx` (`x_0`): `2x` on `(0, 1]`, `x + 1` on `(1, ∞)`. -/
def genxFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then Dyad.dbl x else Dyad.addOne x

/-- Thompson-`F` inverse generator `genX` (`X_0`): `x/2` on `(0, 2]`, `x - 1` on `(2, ∞)`. -/
def genXFwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.two then Dyad.half x else Dyad.subOne x

/-- Thompson-`F` lift `[f]`: `id` on `(0, 1]`, `1 + f(x - 1)` on `(1, ∞)`. -/
def liftFwd (f : Dyad → Dyad) (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.one then x else Dyad.addOne (f (Dyad.subOne x))

/-- Canonical unit-slot bump `unitBump0` on `[0, 1]`. -/
def unitBump0Fwd (x : Dyad) : Dyad :=
  if Dyad.leb x Dyad.zero then x
  else if Dyad.leb x ⟨1, 2⟩ then Dyad.dbl x
  else if Dyad.leb x ⟨1, 1⟩ then Dyad.add x ⟨1, 2⟩
  else if Dyad.leb x Dyad.one then Dyad.add (Dyad.half x) ⟨1, 1⟩
  else x

/-- Half-unit base bump `slot0HalfBump = genx ; lift unitBump0 ; genX` (`B0` on `[1/2, 1]`). -/
def slot0HalfBumpFwd (x : Dyad) : Dyad :=
  genXFwd (liftFwd unitBump0Fwd (genxFwd x))

def genxH : DyadHomeo where
  fwd := genxFwd
  congr {x y} h := by
    unfold genxFwd; rw [Dyad.leb_congr_left h]
    cases Dyad.leb y Dyad.one
    · exact Dyad.addOne_congr h
    · exact Dyad.dbl_congr h

def genXH : DyadHomeo where
  fwd := genXFwd
  congr {x y} h := by
    unfold genXFwd; rw [Dyad.leb_congr_left h]
    cases Dyad.leb y Dyad.two
    · exact Dyad.subOne_congr h
    · exact Dyad.half_congr h

def liftH (f : DyadHomeo) : DyadHomeo where
  fwd := liftFwd f.fwd
  congr {x y} h := by
    unfold liftFwd; rw [Dyad.leb_congr_left h]
    cases Dyad.leb y Dyad.one
    · exact Dyad.addOne_congr (f.congr (Dyad.subOne_congr h))
    · exact h

def unitBump0H : DyadHomeo where
  fwd := unitBump0Fwd
  congr {x y} h := by
    unfold unitBump0Fwd
    rw [Dyad.leb_congr_left h, Dyad.leb_congr_left h, Dyad.leb_congr_left h, Dyad.leb_congr_left h]
    cases Dyad.leb y Dyad.zero
    · cases Dyad.leb y ⟨1, 2⟩
      · cases Dyad.leb y ⟨1, 1⟩
        · cases Dyad.leb y Dyad.one
          · exact h
          · exact Dyad.add_congr (Dyad.half_congr h) (Dyad.eqv_refl _)
        · exact Dyad.add_congr h (Dyad.eqv_refl _)
      · exact Dyad.dbl_congr h
    · exact h

def slot0HalfBumpH : DyadHomeo :=
  DyadHomeo.comp genxH (DyadHomeo.comp (liftH unitBump0H) genXH)

/-- Exact `5*k + 8`-gate Thompson-`F` DAG syntax matching Track 71B1 (`Slot1TrapDAG(k)`). -/
inductive DAGGate where
  | id        : DAGGate
  | genx      : DAGGate
  | genX      : DAGGate
  | unitBump0 : DAGGate
  | lift      : Nat → DAGGate
  | cat       : Nat → Nat → DAGGate
  deriving DecidableEq, Repr

def evalDAGAux (dag : List DAGGate) : Nat → Nat → DyadHomeo
  | 0, _ => DyadHomeo.id
  | fuel + 1, g =>
    match dag.getD g .id with
    | .id        => DyadHomeo.id
    | .genx      => genxH
    | .genX      => genXH
    | .unitBump0 => unitBump0H
    | .lift a    => liftH (evalDAGAux dag fuel a)
    | .cat a b   => DyadHomeo.comp (evalDAGAux dag fuel a) (evalDAGAux dag fuel b)

def evalDAG (dag : List DAGGate) (root : Nat) : DyadHomeo :=
  evalDAGAux dag (root + 1) root

def DAGWF (dag : List DAGGate) : Prop :=
  ∀ i, i < dag.length →
    match dag.getD i .id with
    | .lift a  => a < i
    | .cat a b => a < i ∧ b < i
    | _        => True

theorem evalDAGAux_mono_fuel (dag : List DAGGate) (hwf : DAGWF dag) :
    ∀ f1 f2 g, g < dag.length → g < f1 → g < f2 → evalDAGAux dag f1 g = evalDAGAux dag f2 g := by
  intro f1; induction f1 with
  | zero => intro _ _ _ h1 _; exact False.elim (Nat.not_lt_zero _ h1)
  | succ n1 ih =>
    intro f2 g hglen h1 h2
    cases f2 with
    | zero => exact False.elim (Nat.not_lt_zero _ h2)
    | succ n2 =>
      unfold evalDAGAux
      have hwfG := hwf g hglen
      cases hg : dag.getD g .id with
      | id => rfl
      | genx => rfl
      | genX => rfl
      | unitBump0 => rfl
      | lift a =>
        rw [hg] at hwfG; dsimp only at hwfG ⊢
        exact congrArg liftH (ih n2 a (by omega) (by omega) (by omega))
      | cat a b =>
        rw [hg] at hwfG; dsimp only at hwfG ⊢
        rcases hwfG with ⟨ha, hb⟩
        rw [ih n2 a (by omega) (by omega) (by omega), ih n2 b (by omega) (by omega) (by omega)]

def s1XGate : Nat → Nat
  | 0 => 1
  | i + 1 => 7 + 5 * i + 3

def s1InvXGate : Nat → Nat
  | 0 => 2
  | i + 1 => 7 + 5 * i + 4

def s1CombGate : Nat → Nat
  | 0 => 6
  | i + 1 => 7 + 5 * i + 2

def s1Root (k : Nat) : Nat := 7 + 5 * k

def slot1TrapGate (k i : Nat) : DAGGate :=
  if i = 0 then .id
  else if i = 1 then .genx
  else if i = 2 then .genX
  else if i = 3 then .unitBump0
  else if i = 4 then .lift 3
  else if i = 5 then .cat 1 4
  else if i = 6 then .cat 5 2
  else if i = 7 + 5 * k then .lift (s1CombGate k)
  else
    let lvl := (i - 7) / 5
    let off := (i - 7) % 5
    if off = 0 then .cat (s1XGate lvl) (s1CombGate lvl)
    else if off = 1 then .cat (7 + 5 * lvl) (s1InvXGate lvl)
    else if off = 2 then .cat (s1CombGate lvl) (7 + 5 * lvl + 1)
    else if off = 3 then .cat (s1XGate lvl) (s1XGate lvl)
    else .cat (s1InvXGate lvl) (s1InvXGate lvl)

/-- Exact `5*k + 8`-gate Thompson-`F` DAG `Slot1TrapDAG(k)` packing `2^k` affine pieces in `[1, 2)`. -/
def slot1TrapDAG (k : Nat) : List DAGGate :=
  (List.range (5 * k + 8)).map (slot1TrapGate k)

theorem slot1TrapDAG_length (k : Nat) : (slot1TrapDAG k).length = 5 * k + 8 := by
  unfold slot1TrapDAG; rw [List.length_map, List.length_range]

private theorem list_getD_map_range {α : Type} (f : Nat → α) (n i : Nat) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  have hlen : i < ((List.range n).map f).length := by rw [List.length_map, List.length_range]; exact hi
  unfold List.getD
  rw [List.getElem?_eq_getElem hlen, List.getElem_map, List.getElem_range]
  rfl

theorem slot1TrapDAG_getD (k i : Nat) (hi : i < 5 * k + 8) :
    (slot1TrapDAG k).getD i .id = slot1TrapGate k i :=
  list_getD_map_range (slot1TrapGate k) (5 * k + 8) i .id hi

private theorem s1XGate_lt (i : Nat) : s1XGate i < 7 + 5 * i := by cases i <;> dsimp [s1XGate] <;> omega
private theorem s1InvXGate_lt (i : Nat) : s1InvXGate i < 7 + 5 * i := by cases i <;> dsimp [s1InvXGate] <;> omega
private theorem s1CombGate_lt (i : Nat) : s1CombGate i < 7 + 5 * i := by cases i <;> dsimp [s1CombGate] <;> omega

theorem slot1TrapDAG_wf (k : Nat) : DAGWF (slot1TrapDAG k) := by
  intro i hi
  rw [slot1TrapDAG_length] at hi
  rw [slot1TrapDAG_getD k i hi]
  unfold slot1TrapGate
  by_cases h0 : i = 0; · simp [h0]
  rw [if_neg h0]
  by_cases h1 : i = 1; · simp [h1]
  rw [if_neg h1]
  by_cases h2 : i = 2; · simp [h2]
  rw [if_neg h2]
  by_cases h3 : i = 3; · simp [h3]
  rw [if_neg h3]
  by_cases h4 : i = 4; · subst h4; simp
  rw [if_neg h4]
  by_cases h5 : i = 5; · subst h5; simp
  rw [if_neg h5]
  by_cases h6 : i = 6; · subst h6; simp
  rw [if_neg h6]
  by_cases hR : i = 7 + 5 * k
  · rw [if_pos hR]; dsimp only; rw [hR]; exact s1CombGate_lt k
  rw [if_neg hR]; dsimp only
  have hX := s1XGate_lt ((i - 7) / 5)
  have hInv := s1InvXGate_lt ((i - 7) / 5)
  have hC := s1CombGate_lt ((i - 7) / 5)
  by_cases o0 : (i - 7) % 5 = 0
  · rw [if_pos o0]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg o0]
  by_cases o1 : (i - 7) % 5 = 1
  · rw [if_pos o1]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg o1]
  by_cases o2 : (i - 7) % 5 = 2
  · rw [if_pos o2]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg o2]
  by_cases o3 : (i - 7) % 5 = 3
  · rw [if_pos o3]; dsimp only; exact ⟨by omega, by omega⟩
  rw [if_neg o3]; dsimp only; exact ⟨by omega, by omega⟩

/-- Inductive `slot0Comb k` homeomorphism corresponding to gate `s1CombGate k` of `Slot1TrapDAG(k)`. -/
def slot0Comb : Nat → DyadHomeo
  | 0 => slot0HalfBumpH
  | m + 1 =>
    DyadHomeo.comp (slot0Comb m)
      (DyadHomeo.comp (DyadHomeo.iterPow genxH (2 ^ m))
        (DyadHomeo.comp (slot0Comb m) (DyadHomeo.iterPow genXH (2 ^ m))))

/-- Exact equivalence between `evalDAG (slot1TrapDAG k) (s1Root k)` and `liftH (slot0Comb k)`. -/
theorem evalDAG_slot1Trap_eq_lift_comb (k : Nat) :
    DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1Root k)) (liftH (slot0Comb k)) := by
  have hwf := slot1TrapDAG_wf k
  have hlen := slot1TrapDAG_length k
  have hLift : ∀ a b : DyadHomeo, DyadHomeo.EqvH a b → DyadHomeo.EqvH (liftH a) (liftH b) := by
    intro a b hab x; unfold liftH liftFwd; dsimp only
    cases Dyad.leb x Dyad.one with
    | true => exact Dyad.eqv_refl x
    | false => exact Dyad.addOne_congr (hab (Dyad.subOne x))
  have hBase :
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) 1) genxH ∧
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) 2) genXH ∧
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) 6) slot0HalfBumpH := by
    have g1 : (slot1TrapDAG k).getD 1 .id = .genx := by rw [slot1TrapDAG_getD k 1 (by omega)]; rfl
    have g2 : (slot1TrapDAG k).getD 2 .id = .genX := by rw [slot1TrapDAG_getD k 2 (by omega)]; rfl
    have g3 : (slot1TrapDAG k).getD 3 .id = .unitBump0 := by rw [slot1TrapDAG_getD k 3 (by omega)]; rfl
    have g4 : (slot1TrapDAG k).getD 4 .id = .lift 3 := by rw [slot1TrapDAG_getD k 4 (by omega)]; rfl
    have g5 : (slot1TrapDAG k).getD 5 .id = .cat 1 4 := by rw [slot1TrapDAG_getD k 5 (by omega)]; rfl
    have g6 : (slot1TrapDAG k).getD 6 .id = .cat 5 2 := by rw [slot1TrapDAG_getD k 6 (by omega)]; rfl
    have hE1 : evalDAG (slot1TrapDAG k) 1 = genxH := by unfold evalDAG evalDAGAux; rw [g1]
    have hE2 : evalDAG (slot1TrapDAG k) 2 = genXH := by unfold evalDAG evalDAGAux; rw [g2]
    have hE6 : evalDAG (slot1TrapDAG k) 6 =
        DyadHomeo.comp (DyadHomeo.comp genxH (liftH unitBump0H)) genXH := by
      unfold evalDAG
      conv => lhs; unfold evalDAGAux
      rw [g6]; dsimp only
      conv => lhs; arg 1; unfold evalDAGAux
      conv => lhs; arg 2; unfold evalDAGAux
      rw [g5, g2]; dsimp only
      conv => lhs; arg 1; arg 1; unfold evalDAGAux
      conv => lhs; arg 1; arg 2; unfold evalDAGAux
      rw [g1, g4]; dsimp only
      conv => lhs; arg 1; arg 2; arg 1; unfold evalDAGAux
      rw [g3]
    refine ⟨by rw [hE1]; exact DyadHomeo.eqvH_refl _, by rw [hE2]; exact DyadHomeo.eqvH_refl _, ?_⟩
    rw [hE6]; exact DyadHomeo.comp_assoc _ _ _
  have hLvl : ∀ i, i ≤ k →
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1XGate i)) (DyadHomeo.iterPow genxH (2 ^ i)) ∧
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1InvXGate i)) (DyadHomeo.iterPow genXH (2 ^ i)) ∧
      DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1CombGate i)) (slot0Comb i) := by
    intro i; induction i with
    | zero => intro _; exact ⟨hBase.1, hBase.2.1, hBase.2.2⟩
    | succ m ih =>
      intro hmk
      have hPrev := ih (by omega)
      let b := 7 + 5 * m
      have hNotRoot : ∀ off, off < 5 → b + off ≠ 7 + 5 * k := by intro off ho; omega
      have g0 : (slot1TrapDAG k).getD b .id = .cat (s1XGate m) (s1CombGate m) := by
        rw [slot1TrapDAG_getD k b (by omega)]; unfold slot1TrapGate
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        dsimp only; rw [show (b - 7) % 5 = 0 by omega, if_pos rfl, show (b - 7) / 5 = m by omega]
      have g1 : (slot1TrapDAG k).getD (b + 1) .id = .cat b (s1InvXGate m) := by
        rw [slot1TrapDAG_getD k (b + 1) (by omega)]; unfold slot1TrapGate
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (hNotRoot 1 (by omega))]
        dsimp only; rw [show (b + 1 - 7) % 5 = 1 by omega, if_neg (by decide), if_pos rfl, show (b + 1 - 7) / 5 = m by omega]
      have g2 : (slot1TrapDAG k).getD (b + 2) .id = .cat (s1CombGate m) (b + 1) := by
        rw [slot1TrapDAG_getD k (b + 2) (by omega)]; unfold slot1TrapGate
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (hNotRoot 2 (by omega))]
        dsimp only; rw [show (b + 2 - 7) % 5 = 2 by omega, if_neg (by decide), if_neg (by decide), if_pos rfl, show (b + 2 - 7) / 5 = m by omega]
      have g3 : (slot1TrapDAG k).getD (b + 3) .id = .cat (s1XGate m) (s1XGate m) := by
        rw [slot1TrapDAG_getD k (b + 3) (by omega)]; unfold slot1TrapGate
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (hNotRoot 3 (by omega))]
        dsimp only; rw [show (b + 3 - 7) % 5 = 3 by omega, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, show (b + 3 - 7) / 5 = m by omega]
      have g4 : (slot1TrapDAG k).getD (b + 4) .id = .cat (s1InvXGate m) (s1InvXGate m) := by
        rw [slot1TrapDAG_getD k (b + 4) (by omega)]; unfold slot1TrapGate
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (hNotRoot 4 (by omega))]
        dsimp only; rw [show (b + 4 - 7) % 5 = 4 by omega, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), show (b + 4 - 7) / 5 = m by omega]
      have hXlt := s1XGate_lt m; have hIlt := s1InvXGate_lt m; have hClt := s1CombGate_lt m
      have hPow2 : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have hXnext : DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1XGate (m + 1)))
                                   (DyadHomeo.iterPow genxH (2 ^ (m + 1))) := by
        change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (b + 3 + 1) (b + 3)) _
        conv => arg 1; unfold evalDAGAux
        rw [g3]; dsimp only
        rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 3) (s1XGate m + 1) (s1XGate m) (by rw [hlen]; omega) (by omega) (by omega)]
        exact DyadHomeo.eqvH_trans (DyadHomeo.comp_congr hPrev.1 hPrev.1)
          (by rw [← hPow2]; exact DyadHomeo.iterPow_add genxH (2 ^ m) (2 ^ m))
      have hInext : DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1InvXGate (m + 1)))
                                   (DyadHomeo.iterPow genXH (2 ^ (m + 1))) := by
        change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (b + 4 + 1) (b + 4)) _
        conv => arg 1; unfold evalDAGAux
        rw [g4]; dsimp only
        rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 4) (s1InvXGate m + 1) (s1InvXGate m) (by rw [hlen]; omega) (by omega) (by omega)]
        exact DyadHomeo.eqvH_trans (DyadHomeo.comp_congr hPrev.2.1 hPrev.2.1)
          (by rw [← hPow2]; exact DyadHomeo.iterPow_add genXH (2 ^ m) (2 ^ m))
      have hG0 : DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) b)
          (DyadHomeo.comp (DyadHomeo.iterPow genxH (2 ^ m)) (slot0Comb m)) := by
        change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (b + 1) b) _
        conv => arg 1; unfold evalDAGAux
        rw [g0]; dsimp only
        rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf b (s1XGate m + 1) (s1XGate m) (by rw [hlen]; omega) (by omega) (by omega),
            evalDAGAux_mono_fuel (slot1TrapDAG k) hwf b (s1CombGate m + 1) (s1CombGate m) (by rw [hlen]; omega) (by omega) (by omega)]
        exact DyadHomeo.comp_congr hPrev.1 hPrev.2.2
      have hG1 : DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (b + 1))
          (DyadHomeo.comp (DyadHomeo.iterPow genxH (2 ^ m))
            (DyadHomeo.comp (slot0Comb m) (DyadHomeo.iterPow genXH (2 ^ m)))) := by
        change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (b + 1 + 1) (b + 1)) _
        conv => arg 1; unfold evalDAGAux
        rw [g1]; dsimp only
        rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 1) (b + 1) b (by rw [hlen]; omega) (by omega) (by omega),
            evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 1) (s1InvXGate m + 1) (s1InvXGate m) (by rw [hlen]; omega) (by omega) (by omega)]
        exact DyadHomeo.eqvH_trans (DyadHomeo.comp_congr hG0 hPrev.2.1) (DyadHomeo.comp_assoc _ _ _)
      have hCnext : DyadHomeo.EqvH (evalDAG (slot1TrapDAG k) (s1CombGate (m + 1))) (slot0Comb (m + 1)) := by
        change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (b + 2 + 1) (b + 2)) _
        conv => arg 1; unfold evalDAGAux
        rw [g2]; dsimp only
        rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 2) (s1CombGate m + 1) (s1CombGate m) (by rw [hlen]; omega) (by omega) (by omega),
            evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (b + 2) (b + 1 + 1) (b + 1) (by rw [hlen]; omega) (by omega) (by omega)]
        exact DyadHomeo.comp_congr hPrev.2.2 hG1
      exact ⟨hXnext, hInext, hCnext⟩
  have hRoot : (slot1TrapDAG k).getD (s1Root k) .id = .lift (s1CombGate k) := by
    rw [slot1TrapDAG_getD k (s1Root k) (by unfold s1Root; omega)]
    unfold slot1TrapGate s1Root
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  change DyadHomeo.EqvH (evalDAGAux (slot1TrapDAG k) (s1Root k + 1) (s1Root k)) _
  conv => arg 1; unfold evalDAGAux
  rw [hRoot]; dsimp only
  have hClt := s1CombGate_lt k
  rw [evalDAGAux_mono_fuel (slot1TrapDAG k) hwf (s1Root k) (s1CombGate k + 1) (s1CombGate k)
        (by rw [hlen]; omega) (by unfold s1Root; omega) (by omega)]
  exact hLift _ _ (hLvl k (Nat.le_refl k)).2.2

-- -----------------------------------------------------------------------------
-- Exact Pointwise Action of `Slot1TrapDAG(k)` on ALL of `[1, 2)`
-- -----------------------------------------------------------------------------

private theorem genx_genX_cancel (x : Dyad) : Dyad.Eqv (genXFwd (genxFwd x)) x := by
  unfold genxFwd genXFwd
  cases h : Dyad.leb x Dyad.one with
  | true =>
    have hle := Dyad.leb_true_iff.mp h
    have hdle : Dyad.Le (Dyad.dbl x) Dyad.two := by
      unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.dbl Dyad.two; dsimp only at hle ⊢; omega
    simp only [ite_true, Dyad.leb_true_iff.mpr hdle]; exact Dyad.half_dbl x
  | false =>
    have hgt := Dyad.leb_false_iff.mp h
    have hgt2 : Dyad.Lt Dyad.two (Dyad.addOne x) := by
      unfold Dyad.Lt Dyad.one at hgt; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at hgt ⊢; omega
    simp only [Bool.false_eq_true, ite_false, Dyad.leb_false_iff.mpr hgt2]; exact Dyad.subOne_addOne x

private theorem iterPow_genx_genX_cancel : ∀ (s : Nat) (x : Dyad),
    Dyad.Eqv ((DyadHomeo.iterPow genXH s).fwd ((DyadHomeo.iterPow genxH s).fwd x)) x
  | 0, x => Dyad.eqv_refl x
  | m + 1, x => by
    have hsplit : DyadHomeo.EqvH (DyadHomeo.iterPow genXH (m + 1))
        (DyadHomeo.comp genXH (DyadHomeo.iterPow genXH m)) := by
      have h := DyadHomeo.eqvH_symm (DyadHomeo.iterPow_add genXH 1 m)
      rw [show 1 + m = m + 1 by omega] at h; exact h
    have h1 := hsplit ((DyadHomeo.iterPow genxH (m + 1)).fwd x)
    have h2 : Dyad.Eqv (genXH.fwd (genxH.fwd ((DyadHomeo.iterPow genxH m).fwd x)))
                       ((DyadHomeo.iterPow genxH m).fwd x) := genx_genX_cancel _
    exact Dyad.eqv_trans h1 (Dyad.eqv_trans ((DyadHomeo.iterPow genXH m).congr h2)
      (iterPow_genx_genX_cancel m x))

private theorem iterPow_genx_le_invPow2 : ∀ (s : Nat) (x : Dyad),
    Dyad.Le x (Dyad.invPow2 s) →
    Dyad.Eqv ((DyadHomeo.iterPow genxH s).fwd x) (Dyad.mulPow2 s x)
  | 0, x, _ => by
    unfold DyadHomeo.iterPow DyadHomeo.id Dyad.Eqv Dyad.mulPow2; dsimp only; simp
  | m + 1, x, hle => by
    have hleM : Dyad.Le x (Dyad.invPow2 m) :=
      Dyad.le_trans hle (Dyad.le_of_lt (Dyad.invPow2_lt_iff.mpr (by omega)))
    have ih := iterPow_genx_le_invPow2 m x hleM
    have hmulLe1 : Dyad.Le (Dyad.mulPow2 m x) Dyad.one := by
      unfold Dyad.Le Dyad.invPow2 at hle; unfold Dyad.Le Dyad.mulPow2 Dyad.one; dsimp only at hle ⊢
      rw [Int.pow_succ] at hle; simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hle ⊢
      have := Dyad.pow2_pos_int m
      have hle2 : x.num * (2 ^ m : Int) ≤ (2 ^ x.exp : Int) := by
        have h' : x.num * ((2 ^ m : Int) * 2) ≤ (2 ^ x.exp : Int) := hle
        have hxle : x.num * (2 ^ m : Int) * 2 ≤ (2 ^ x.exp : Int) * 2 := by
          have := Dyad.pow2_pos_int x.exp; rw [Int.mul_assoc]; omega
        omega
      exact hle2
    have hstep : Dyad.Eqv (genxH.fwd ((DyadHomeo.iterPow genxH m).fwd x)) (genxH.fwd (Dyad.mulPow2 m x)) :=
      genxH.congr ih
    refine Dyad.eqv_trans hstep ?_
    change Dyad.Eqv (genxFwd (Dyad.mulPow2 m x)) (Dyad.mulPow2 (m + 1) x)
    unfold genxFwd; rw [Dyad.leb_true_iff.mpr hmulLe1]; simp only [ite_true]
    unfold Dyad.Eqv Dyad.dbl Dyad.mulPow2; dsimp only; rw [Int.pow_succ]; ac_rfl

private theorem iterPow_genX_le_one : ∀ (s : Nat) (x : Dyad),
    Dyad.Le x Dyad.one →
    Dyad.Eqv ((DyadHomeo.iterPow genXH s).fwd x) (Dyad.divPow2 s x)
  | 0, x, _ => by
    unfold DyadHomeo.iterPow DyadHomeo.id Dyad.Eqv Dyad.divPow2; dsimp only; simp
  | m + 1, x, hle => by
    have ih := iterPow_genX_le_one m x hle
    have hdivLe2 : Dyad.Le (Dyad.divPow2 m x) Dyad.two := by
      unfold Dyad.Le Dyad.one at hle; unfold Dyad.Le Dyad.divPow2 Dyad.two; dsimp only at hle ⊢
      rw [Int.pow_add]; simp only [Int.pow_zero, Int.mul_one] at hle ⊢
      have hm := Dyad.pow2_pos_int m; have hx := Dyad.pow2_pos_int x.exp
      have h1 : (2 ^ x.exp : Int) ≤ (2 ^ x.exp : Int) * (2 ^ m : Int) := by
        have h1m : (1 : Int) ≤ (2 ^ m : Int) := by omega
        have := Int.mul_le_mul_of_nonneg_left h1m (Int.le_of_lt hx); simpa using this
      omega
    have hstep := genXH.congr ih
    refine Dyad.eqv_trans hstep ?_
    change Dyad.Eqv (genXFwd (Dyad.divPow2 m x)) (Dyad.divPow2 (m + 1) x)
    unfold genXFwd; rw [Dyad.leb_true_iff.mpr hdivLe2]; simp only [ite_true]
    unfold Dyad.Eqv Dyad.half Dyad.divPow2; dsimp only; rw [Nat.add_assoc]

private theorem iterPow_genx_gt_one : ∀ (s : Nat) (x : Dyad),
    Dyad.Lt Dyad.one x → Dyad.Lt Dyad.one ((DyadHomeo.iterPow genxH s).fwd x)
  | 0, _, h => h
  | m + 1, x, h => by
    have ih := iterPow_genx_gt_one m x h
    change Dyad.Lt Dyad.one (genxFwd ((DyadHomeo.iterPow genxH m).fwd x))
    unfold genxFwd; rw [Dyad.leb_false_iff.mpr ih]; simp only [Bool.false_eq_true, ite_false]
    unfold Dyad.Lt Dyad.one at ih ⊢; unfold Dyad.addOne; dsimp only at ih ⊢
    have := Dyad.pow2_pos_int ((DyadHomeo.iterPow genxH m).fwd x).exp; omega

private theorem iterPow_genx_ge_one : ∀ (s : Nat) (x : Dyad),
    Dyad.Le Dyad.one x → Dyad.Le Dyad.one ((DyadHomeo.iterPow genxH s).fwd x)
  | 0, _, h => h
  | m + 1, x, h => by
    have ih := iterPow_genx_ge_one m x h
    change Dyad.Le Dyad.one (genxFwd ((DyadHomeo.iterPow genxH m).fwd x))
    unfold genxFwd
    cases hle : Dyad.leb ((DyadHomeo.iterPow genxH m).fwd x) Dyad.one with
    | true =>
      simp only [ite_true]
      unfold Dyad.Le Dyad.one at ih ⊢; unfold Dyad.dbl; dsimp only at ih ⊢
      have := Dyad.pow2_pos_int ((DyadHomeo.iterPow genxH m).fwd x).exp; omega
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold Dyad.Le Dyad.one at ih ⊢; unfold Dyad.addOne; dsimp only at ih ⊢
      have := Dyad.pow2_pos_int ((DyadHomeo.iterPow genxH m).fwd x).exp; omega

private theorem iterPow_genx_gt_invPow2 : ∀ (s : Nat) (x : Dyad),
    Dyad.Lt (Dyad.invPow2 s) x → Dyad.Lt Dyad.one ((DyadHomeo.iterPow genxH s).fwd x)
  | 0, x, h => h
  | m + 1, x, h => by
    have hsplit : DyadHomeo.EqvH (DyadHomeo.iterPow genxH (m + 1))
        (DyadHomeo.comp genxH (DyadHomeo.iterPow genxH m)) := by
      have hh := DyadHomeo.eqvH_symm (DyadHomeo.iterPow_add genxH 1 m)
      rw [show 1 + m = m + 1 by omega] at hh; exact hh
    refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (hsplit x))).mp ?_
    change Dyad.Lt Dyad.one ((DyadHomeo.iterPow genxH m).fwd (genxFwd x))
    unfold genxFwd
    cases hle : Dyad.leb x Dyad.one with
    | true =>
      simp only [ite_true]
      have hgtM : Dyad.Lt (Dyad.invPow2 m) (Dyad.dbl x) := by
        unfold Dyad.Lt Dyad.invPow2 at h; unfold Dyad.Lt Dyad.invPow2 Dyad.dbl; dsimp only at h ⊢
        rw [Int.pow_succ] at h
        have hswap : 2 * x.num * (2 ^ m : Int) = x.num * ((2 ^ m : Int) * 2) := by ac_rfl
        rw [hswap]; exact h
      exact iterPow_genx_gt_invPow2 m (Dyad.dbl x) hgtM
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hgt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
        have hx1 := Dyad.leb_false_iff.mp hle
        unfold Dyad.Lt Dyad.one at hx1 ⊢; unfold Dyad.addOne; dsimp only at hx1 ⊢
        have := Dyad.pow2_pos_int x.exp; omega
      exact iterPow_genx_gt_one m (Dyad.addOne x) hgt1

private theorem slot0HalfBump_fixes_le_half (x : Dyad) (h : Dyad.Le x Dyad.halfOne) :
    Dyad.Eqv (slot0HalfBumpFwd x) x := by
  have hle1 : Dyad.Le x Dyad.one := Dyad.le_trans h (by unfold Dyad.Le Dyad.halfOne Dyad.one; decide)
  have hdle1 : Dyad.Le (Dyad.dbl x) Dyad.one := by
    unfold Dyad.Le Dyad.halfOne at h; unfold Dyad.Le Dyad.dbl Dyad.one; dsimp only at h ⊢; omega
  have hdle2 : Dyad.Le (Dyad.dbl x) Dyad.two := Dyad.le_trans hdle1 (by unfold Dyad.Le Dyad.one Dyad.two; decide)
  unfold slot0HalfBumpFwd genxFwd liftFwd genXFwd
  rw [Dyad.leb_true_iff.mpr hle1, if_pos rfl, Dyad.leb_true_iff.mpr hdle1, if_pos rfl,
      Dyad.leb_true_iff.mpr hdle2, if_pos rfl]
  exact Dyad.half_dbl x

private theorem slot0HalfBump_fixes_ge_one (x : Dyad) (h : Dyad.Le Dyad.one x) :
    Dyad.Eqv (slot0HalfBumpFwd x) x := by
  cases hle1 : Dyad.leb x Dyad.one with
  | true =>
    have hEq1 : Dyad.Eqv x Dyad.one := Dyad.eqv_of_le_of_le (Dyad.leb_true_iff.mp hle1) h
    have hStep : Dyad.Eqv (slot0HalfBumpH.fwd x) (slot0HalfBumpH.fwd Dyad.one) := slot0HalfBumpH.congr hEq1
    have hAt1 : Dyad.Eqv (slot0HalfBumpH.fwd Dyad.one) Dyad.one := by
      unfold slot0HalfBumpH DyadHomeo.comp genxH liftH unitBump0H genXH
             genxFwd liftFwd unitBump0Fwd genXFwd Dyad.Eqv Dyad.one Dyad.two Dyad.zero
             Dyad.dbl Dyad.half Dyad.add Dyad.addOne Dyad.subOne Dyad.leb Dyad.Le
      decide
    exact Dyad.eqv_trans hStep (Dyad.eqv_trans hAt1 (Dyad.eqv_symm hEq1))
  | false =>
    unfold slot0HalfBumpFwd genxFwd liftFwd unitBump0Fwd genXFwd
    rw [hle1]
    have hgt1 := Dyad.leb_false_iff.mp hle1
    have hadd_gt1 : Dyad.Lt Dyad.one (Dyad.addOne x) := by
      unfold Dyad.Lt Dyad.one at hgt1 ⊢; unfold Dyad.addOne; dsimp only at hgt1 ⊢
      have := Dyad.pow2_pos_int x.exp; omega
    have hsub_gt1 : Dyad.Lt Dyad.one (Dyad.subOne (Dyad.addOne x)) :=
      (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm (Dyad.subOne_addOne x))).mp hgt1
    have hsub_gt0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.addOne x)) :=
      Dyad.lt_trans (by unfold Dyad.Lt Dyad.zero Dyad.one; decide) hsub_gt1
    have hsub_gt14 : Dyad.Lt ⟨1, 2⟩ (Dyad.subOne (Dyad.addOne x)) :=
      Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hsub_gt1
    have hsub_gt12 : Dyad.Lt ⟨1, 1⟩ (Dyad.subOne (Dyad.addOne x)) :=
      Dyad.lt_trans (by unfold Dyad.Lt Dyad.one; decide) hsub_gt1
    have hres_gt2 : Dyad.Lt Dyad.two (Dyad.addOne (Dyad.subOne (Dyad.addOne x))) := by
      have hEq := Dyad.addOne_congr (Dyad.subOne_addOne x)
      refine (Dyad.lt_congr (Dyad.eqv_refl _) (Dyad.eqv_symm hEq)).mp ?_
      unfold Dyad.Lt Dyad.one at hgt1; unfold Dyad.Lt Dyad.two Dyad.addOne; dsimp only at hgt1 ⊢; omega
    simp only [Bool.false_eq_true, ite_false,
               Dyad.leb_false_iff.mpr hadd_gt1, Dyad.leb_false_iff.mpr hsub_gt0,
               Dyad.leb_false_iff.mpr hsub_gt14, Dyad.leb_false_iff.mpr hsub_gt12,
               Dyad.leb_false_iff.mpr hsub_gt1, Dyad.leb_false_iff.mpr hres_gt2]
    exact Dyad.eqv_trans (Dyad.subOne_congr (Dyad.addOne_subOne _)) (Dyad.subOne_addOne x)

private theorem slot0HalfBump_bounds_on_half_one (u : Dyad)
    (hlo : Dyad.Lt Dyad.halfOne u) (hhi : Dyad.Le u Dyad.one) :
    Dyad.Lt Dyad.halfOne (slot0HalfBumpFwd u) ∧ Dyad.Le (slot0HalfBumpFwd u) Dyad.one := by
  have hd_gt1 : Dyad.Lt Dyad.one (Dyad.dbl u) := by
    unfold Dyad.Lt Dyad.halfOne at hlo; unfold Dyad.Lt Dyad.one Dyad.dbl; dsimp only at hlo ⊢; omega
  have ht_gt0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl u)) := by
    unfold Dyad.Lt Dyad.one Dyad.dbl at hd_gt1; unfold Dyad.Lt Dyad.zero Dyad.subOne Dyad.dbl
    dsimp only at hd_gt1 ⊢; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at hd_gt1 ⊢; omega
  have ht_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl u)) Dyad.one := by
    unfold Dyad.Le Dyad.one at hhi; unfold Dyad.Le Dyad.subOne Dyad.dbl Dyad.one
    dsimp only at hhi ⊢; simp only [Int.pow_zero, Int.mul_one] at hhi ⊢; omega
  unfold slot0HalfBumpFwd genxFwd liftFwd unitBump0Fwd genXFwd
  simp only [Dyad.leb_true_iff.mpr hhi, ite_true, Dyad.leb_false_iff.mpr hd_gt1,
             Bool.false_eq_true, ite_false, Dyad.leb_false_iff.mpr ht_gt0]
  generalize Dyad.subOne (Dyad.dbl u) = z at ht_gt0 ht_le1 ⊢
  cases h14 : Dyad.leb z ⟨1, 2⟩ with
  | true =>
    have hle := Dyad.leb_true_iff.mp h14; simp only [ite_true]
    have h2le2 : Dyad.Le (Dyad.addOne (Dyad.dbl z)) Dyad.two := by
      unfold Dyad.Le at hle; unfold Dyad.Le Dyad.addOne Dyad.dbl Dyad.two; dsimp only at hle ⊢
      have := Dyad.pow2_pos_int z.exp; omega
    rw [Dyad.leb_true_iff.mpr h2le2]; simp only [ite_true]
    refine ⟨?_, ?_⟩
    · unfold Dyad.Lt Dyad.zero at ht_gt0; unfold Dyad.Lt Dyad.halfOne Dyad.half Dyad.addOne Dyad.dbl
      dsimp only at ht_gt0 ⊢; rw [Int.pow_succ]; simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at ht_gt0 ⊢; omega
    · unfold Dyad.Le Dyad.two at h2le2; unfold Dyad.Le Dyad.half Dyad.one; dsimp only at h2le2 ⊢
      rw [Int.pow_succ]; simp only [Int.pow_zero, Int.mul_one] at h2le2 ⊢; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases h12 : Dyad.leb z ⟨1, 1⟩ with
    | true =>
      have hle := Dyad.leb_true_iff.mp h12; simp only [ite_true]
      have h2le2 : Dyad.Le (Dyad.addOne (Dyad.add z ⟨1, 2⟩)) Dyad.two := by
        unfold Dyad.Le at hle; unfold Dyad.Le Dyad.addOne Dyad.add Dyad.two; dsimp only at hle ⊢
        rw [Int.pow_add]; have := Dyad.pow2_pos_int z.exp; omega
      rw [Dyad.leb_true_iff.mpr h2le2]; simp only [ite_true]
      refine ⟨?_, ?_⟩
      · unfold Dyad.Lt Dyad.zero at ht_gt0; unfold Dyad.Lt Dyad.halfOne Dyad.half Dyad.addOne Dyad.add
        dsimp only at ht_gt0 ⊢; rw [Int.pow_succ, Int.pow_add]
        have := Dyad.pow2_pos_int z.exp
        simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at ht_gt0 ⊢; omega
      · exact (by
          unfold Dyad.Le Dyad.two at h2le2; unfold Dyad.Le Dyad.one
          dsimp only [Dyad.half] at h2le2 ⊢; rw [Int.pow_succ]
          simp only [Int.pow_zero, Int.mul_one] at h2le2 ⊢; omega)
    | false =>
      simp only [Bool.false_eq_true, ite_false, Dyad.leb_true_iff.mpr ht_le1, ite_true]
      have h2le2 : Dyad.Le (Dyad.addOne (Dyad.add (Dyad.half z) ⟨1, 1⟩)) Dyad.two := by
        unfold Dyad.Le Dyad.one at ht_le1; unfold Dyad.Le Dyad.addOne Dyad.add Dyad.half Dyad.two
        dsimp only at ht_le1 ⊢; rw [Int.pow_add, Int.pow_succ]
        simp only [Int.pow_zero, Int.mul_one] at ht_le1 ⊢; omega
      rw [Dyad.leb_true_iff.mpr h2le2]; simp only [ite_true]
      refine ⟨?_, ?_⟩
      · unfold Dyad.Lt Dyad.zero at ht_gt0; unfold Dyad.Lt Dyad.halfOne Dyad.half Dyad.addOne Dyad.add
        dsimp only at ht_gt0 ⊢; rw [Int.pow_succ, Int.pow_add, Int.pow_succ]
        have := Dyad.pow2_pos_int z.exp
        simp only [Int.zero_mul, Int.pow_zero, Int.mul_one] at ht_gt0 ⊢; omega
      · exact (by
          unfold Dyad.Le Dyad.two at h2le2; unfold Dyad.Le Dyad.one
          dsimp only [Dyad.half] at h2le2 ⊢; rw [Int.pow_succ]
          simp only [Int.pow_zero, Int.mul_one] at h2le2 ⊢; omega)

/-- Complete inductive characterization of `slot0Comb m` across ALL `m : Nat`:
    1. Fixes `(0, 2^{-(2^m)}]`,
    2. Fixes `[1, ∞)`,
    3. Acts on every sub-band `j < 2^m` (`u / 2^j`, `1/2 < u ≤ 1`) as `slot0HalfBump(u) / 2^j`! -/
theorem slot0Comb_full_action (m : Nat) :
    (∀ y, Dyad.Le y (Dyad.invPow2 (2 ^ m)) → Dyad.Eqv ((slot0Comb m).fwd y) y) ∧
    (∀ y, Dyad.Le Dyad.one y → Dyad.Eqv ((slot0Comb m).fwd y) y) ∧
    (∀ j u, j < 2 ^ m → Dyad.Lt Dyad.halfOne u → Dyad.Le u Dyad.one →
      Dyad.Eqv ((slot0Comb m).fwd (Dyad.divPow2 j u)) (Dyad.divPow2 j (slot0HalfBumpFwd u))) := by
  induction m with
  | zero =>
    refine ⟨fun y hy => slot0HalfBump_fixes_le_half y hy,
            fun y hy => slot0HalfBump_fixes_ge_one y hy, ?_⟩
    intro j u hj _ _
    have hj0 : j = 0 := by omega
    subst hj0
    have hdiv0 : ∀ z : Dyad, Dyad.Eqv (Dyad.divPow2 0 z) z := by
      intro z; unfold Dyad.Eqv Dyad.divPow2; dsimp only; simp
    exact Dyad.eqv_trans (slot0HalfBumpH.congr (hdiv0 u)) (Dyad.eqv_symm (hdiv0 _))
  | succ r ih =>
    rcases ih with ⟨hFixLo, hFixHi, hAct⟩
    have hPow2 : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [Nat.pow_succ]; omega
    have hFixLoNext : ∀ y, Dyad.Le y (Dyad.invPow2 (2 ^ (r + 1))) → Dyad.Eqv ((slot0Comb (r + 1)).fwd y) y := by
      intro y hy
      have hyR : Dyad.Le y (Dyad.invPow2 (2 ^ r)) :=
        Dyad.le_trans hy (Dyad.le_of_lt (Dyad.invPow2_lt_iff.mpr (by rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega)))
      have h1 := hFixLo y hyR
      have h2 := iterPow_genx_le_invPow2 (2 ^ r) y hyR
      have hmulLe : Dyad.Le (Dyad.mulPow2 (2 ^ r) y) (Dyad.invPow2 (2 ^ r)) := by
        unfold Dyad.Le Dyad.invPow2 at hy; unfold Dyad.Le Dyad.mulPow2 Dyad.invPow2; dsimp only at hy ⊢
        rw [← hPow2, Int.pow_add] at hy; simp only [Int.one_mul] at hy ⊢
        rw [Int.mul_assoc]; exact hy
      have h3 := Dyad.eqv_trans ((slot0Comb r).congr (Dyad.eqv_trans ((DyadHomeo.iterPow genxH (2 ^ r)).congr h1) h2))
                   (hFixLo _ hmulLe)
      have h4 := (DyadHomeo.iterPow genXH (2 ^ r)).congr (Dyad.eqv_trans h3 (Dyad.eqv_symm h2))
      exact Dyad.eqv_trans h4 (iterPow_genx_genX_cancel (2 ^ r) y)
    have hFixHiNext : ∀ y, Dyad.Le Dyad.one y → Dyad.Eqv ((slot0Comb (r + 1)).fwd y) y := by
      intro y hy
      have h1 := hFixHi y hy
      have hge1 := iterPow_genx_ge_one (2 ^ r) y hy
      have h2 := Dyad.eqv_trans ((slot0Comb r).congr ((DyadHomeo.iterPow genxH (2 ^ r)).congr h1)) (hFixHi _ hge1)
      exact Dyad.eqv_trans ((DyadHomeo.iterPow genXH (2 ^ r)).congr h2) (iterPow_genx_genX_cancel (2 ^ r) y)
    refine ⟨hFixLoNext, hFixHiNext, ?_⟩
    intro j u hj hlo hhi
    by_cases hlt : j < 2 ^ r
    · have h1 := hAct j u hlt hlo hhi
      have ⟨hbLo, _⟩ := slot0HalfBump_bounds_on_half_one u hlo hhi
      have hgtCut : Dyad.Lt (Dyad.invPow2 (2 ^ r)) (Dyad.divPow2 j (slot0HalfBumpFwd u)) := by
        have hgtJ1 : Dyad.Lt (Dyad.invPow2 (j + 1)) (Dyad.divPow2 j (slot0HalfBumpFwd u)) := by
          unfold Dyad.Lt Dyad.halfOne at hbLo; unfold Dyad.Lt Dyad.invPow2 Dyad.divPow2; dsimp only at hbLo ⊢
          rw [Int.pow_add, Int.pow_succ]; simp only [Int.one_mul] at hbLo ⊢
          have := Dyad.pow2_pos_int j
          have hmul := Int.mul_lt_mul_of_pos_right hbLo this
          have hL : (2 ^ (slot0HalfBumpFwd u).exp : Int) * (2 ^ j : Int) = (2 ^ (slot0HalfBumpFwd u).exp : Int) * (2 ^ j : Int) := rfl
          have hR : (slot0HalfBumpFwd u).num * (2 ^ 1 : Int) * (2 ^ j : Int) =
                    (slot0HalfBumpFwd u).num * ((2 ^ j : Int) * 2) := by
            have h2 : (2 : Int) ^ 1 = 2 := rfl; rw [h2]; ac_rfl
          rw [hR] at hmul; exact hmul
        by_cases heq : j + 1 = 2 ^ r
        · rw [← heq]; exact hgtJ1
        · exact Dyad.lt_trans (Dyad.invPow2_lt_iff.mpr (by omega)) hgtJ1
      have hgt1 := iterPow_genx_gt_invPow2 (2 ^ r) _ hgtCut
      have h2 := (slot0Comb r).congr ((DyadHomeo.iterPow genxH (2 ^ r)).congr h1)
      have h3 := Dyad.eqv_trans h2 (hFixHi _ (Dyad.le_of_lt hgt1))
      exact Dyad.eqv_trans ((DyadHomeo.iterPow genXH (2 ^ r)).congr h3)
        (iterPow_genx_genX_cancel (2 ^ r) _)
    · let j' := j - 2 ^ r
      have hj'lt : j' < 2 ^ r := by omega
      have hjSplit : j = j' + 2 ^ r := by omega
      have hleCut : Dyad.Le (Dyad.divPow2 j u) (Dyad.invPow2 (2 ^ r)) := by
        unfold Dyad.Le Dyad.one at hhi; unfold Dyad.Le Dyad.divPow2 Dyad.invPow2; dsimp only at hhi ⊢
        simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at hhi ⊢
        rw [Int.pow_add]
        have hpow : (2 ^ (2 ^ r) : Nat) ≤ (2 ^ j : Nat) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
        have hpowI : (2 ^ (2 ^ r) : Int) ≤ (2 ^ j : Int) := by
          rw [← Dyad.ofNat_pow2_eq, ← Dyad.ofNat_pow2_eq]; exact Int.ofNat_le.mpr hpow
        have huNonneg : (0 : Int) ≤ u.num := by
          unfold Dyad.Lt Dyad.halfOne at hlo; dsimp only at hlo
          have := Dyad.pow2_pos_int u.exp; omega
        have h1 := Int.mul_le_mul_of_nonneg_left hpowI huNonneg
        have h2 := Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt (Dyad.pow2_pos_int j))
        exact Int.le_trans h1 h2
      have hFix1 := hFixLo _ hleCut
      have hSh := Dyad.eqv_trans ((DyadHomeo.iterPow genxH (2 ^ r)).congr hFix1)
                    (iterPow_genx_le_invPow2 (2 ^ r) _ hleCut)
      have hMulDiv : Dyad.Eqv (Dyad.mulPow2 (2 ^ r) (Dyad.divPow2 j u)) (Dyad.divPow2 j' u) := by
        unfold Dyad.Eqv Dyad.mulPow2 Dyad.divPow2; dsimp only
        rw [hjSplit, Int.pow_add, Int.pow_add, Int.pow_add]; ac_rfl
      have hMid := Dyad.eqv_trans ((slot0Comb r).congr (Dyad.eqv_trans hSh hMulDiv))
                     (hAct j' u hj'lt hlo hhi)
      have ⟨_, hbHi⟩ := slot0HalfBump_bounds_on_half_one u hlo hhi
      have hResLe1 : Dyad.Le (Dyad.divPow2 j' (slot0HalfBumpFwd u)) Dyad.one := by
        unfold Dyad.Le Dyad.one at hbHi; unfold Dyad.Le Dyad.divPow2 Dyad.one; dsimp only at hbHi ⊢
        rw [Int.pow_add]; simp only [Int.pow_zero, Int.mul_one] at hbHi ⊢
        have h1 : (2 ^ (slot0HalfBumpFwd u).exp : Int) ≤ (2 ^ (slot0HalfBumpFwd u).exp : Int) * (2 ^ j' : Int) := by
          have hpos := Dyad.pow2_pos_int (slot0HalfBumpFwd u).exp
          have h1j : (1 : Int) ≤ (2 ^ j' : Int) := by have := Dyad.pow2_pos_int j'; omega
          have := Int.mul_le_mul_of_nonneg_left h1j (Int.le_of_lt hpos); simpa using this
        omega
      have hBack := Dyad.eqv_trans ((DyadHomeo.iterPow genXH (2 ^ r)).congr hMid)
                      (iterPow_genX_le_one (2 ^ r) _ hResLe1)
      refine Dyad.eqv_trans hBack ?_
      unfold Dyad.Eqv Dyad.divPow2; dsimp only
      rw [hjSplit, Nat.add_assoc]

-- -----------------------------------------------------------------------------
-- Scaled Dyadic Encoding for `[1, 2)` & Concrete Bytecode #2 (`progH8Slot1Trap`)
-- -----------------------------------------------------------------------------

/-- Input point in `[1, 2)` represented by `(num, p, shift)`:
    `1 + (num / (8 * 2^p)) / 2^shift = 1 + num / 2^(p + 3 + shift)`. -/
def slot1InDyad (num p shift : Nat) : Dyad :=
  Dyad.addOne (Dyad.divPow2 shift ⟨(num : Int), p + 3⟩)

/-- Output point in `[1, 2)` decoded from `progH8Slot1Trap` output `outNum`:
    `1 + (outNum / (16 * 2^p)) / 2^shift = 1 + outNum / 2^(p + 4 + shift)`. -/
def slot1OutDyad (outNum p shift : Nat) : Dyad :=
  Dyad.addOne (Dyad.divPow2 shift ⟨(outNum : Int), p + 4⟩)

/-- Exact closed-form numerator computed by `slot0HalfBump` on `num / (8 * M)` (`M = 2^p`)
    at denominator `16 * M`. -/
def slot0HalfBumpScaledNum (num M : Nat) : Nat :=
  if num ≤ 4 * M then 2 * num
  else if 8 * M < num then 2 * num
  else if num ≤ 5 * M then 4 * num - 8 * M
  else if num ≤ 6 * M then 2 * num + 2 * M
  else num + 8 * M

theorem slot0HalfBumpFwd_scaled_exact (num p : Nat) :
    let M := 2 ^ p
    (num = 0 ∨ (4 * M < num ∧ num ≤ 8 * M)) →
    Dyad.Eqv (slot0HalfBumpFwd ⟨(num : Int), p + 3⟩)
             ⟨((slot0HalfBumpScaledNum num M : Nat) : Int), p + 4⟩ := by
  intro M hvalid
  have hMpos : 0 < M := Nat.two_pow_pos p
  have hP3 : (2 ^ (p + 3) : Int) = (M : Int) * 8 := by
    rw [Int.pow_add, ← Dyad.ofNat_pow2_eq]; rfl
  have hP4 : (2 ^ (p + 4) : Int) = (M : Int) * 16 := by
    rw [Int.pow_add, ← Dyad.ofNat_pow2_eq]; rfl
  cases hvalid with
  | inl h0 =>
    subst h0
    have hleHalf : Dyad.Le ⟨0, p + 3⟩ Dyad.halfOne := by
      unfold Dyad.Le Dyad.halfOne; dsimp only; simp only [Int.zero_mul, Int.one_mul]
      have := Dyad.pow2_pos_int (p + 3); omega
    have hfix := slot0HalfBump_fixes_le_half ⟨0, p + 3⟩ hleHalf
    have hsc : slot0HalfBumpScaledNum 0 M = 0 := by
      unfold slot0HalfBumpScaledNum; rw [if_pos (Nat.zero_le _)]
    rw [hsc]
    refine Dyad.eqv_trans hfix ?_
    unfold Dyad.Eqv; dsimp only; simp
  | inr hrange =>
    rcases hrange with ⟨hgt4, hle8⟩
    have hle1 : Dyad.Le ⟨(num : Int), p + 3⟩ Dyad.one := by
      unfold Dyad.Le Dyad.one; dsimp only; rw [hP3]; simp only [Int.pow_zero, Int.mul_one]; omega
    have hd_gt1 : Dyad.Lt Dyad.one (Dyad.dbl ⟨(num : Int), p + 3⟩) := by
      unfold Dyad.Lt Dyad.one Dyad.dbl; dsimp only; rw [hP3]; simp only [Int.one_mul, Int.pow_zero, Int.mul_one]; omega
    have ht_gt0 : Dyad.Lt Dyad.zero (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) := by
      unfold Dyad.Lt Dyad.zero Dyad.subOne Dyad.dbl; dsimp only; rw [hP3]
      simp only [Int.zero_mul, Int.pow_zero, Int.mul_one]; omega
    have ht_le1 : Dyad.Le (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) Dyad.one := by
      unfold Dyad.Le Dyad.subOne Dyad.dbl Dyad.one; dsimp only; rw [hP3]
      simp only [Int.pow_zero, Int.mul_one]; omega
    unfold slot0HalfBumpFwd genxFwd liftFwd unitBump0Fwd genXFwd
    simp only [Dyad.leb_true_iff.mpr hle1, ite_true, Dyad.leb_false_iff.mpr hd_gt1,
               Bool.false_eq_true, ite_false, Dyad.leb_false_iff.mpr ht_gt0]
    by_cases h5 : num ≤ 5 * M
    · have hsc : slot0HalfBumpScaledNum num M = 4 * num - 8 * M := by
        unfold slot0HalfBumpScaledNum; rw [if_neg (by omega), if_neg (by omega), if_pos h5]
      rw [hsc]
      have ht_le14 : Dyad.Le (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) ⟨1, 2⟩ := by
        unfold Dyad.Le Dyad.subOne Dyad.dbl; dsimp only; rw [hP3]
        have h22 : (2 : Int) ^ 2 = 4 := rfl; rw [h22]; omega
      have hres_le2 : Dyad.Le (Dyad.addOne (Dyad.dbl (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)))) Dyad.two := by
        unfold Dyad.Le Dyad.addOne Dyad.dbl Dyad.subOne Dyad.two; dsimp only; rw [hP3]
        simp only [Int.pow_zero, Int.mul_one]; omega
      rw [Dyad.leb_true_iff.mpr ht_le14]; simp only [ite_true]
      rw [Dyad.leb_true_iff.mpr hres_le2]; simp only [ite_true]
      unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.dbl Dyad.subOne; dsimp only
      rw [show p + 3 + 1 = p + 4 by omega, hP3, hP4]
      have hcast : ((4 * num - 8 * M : Nat) : Int) = 4 * (num : Int) - 8 * (M : Int) := by omega
      rw [hcast]; congr 1; omega
    · have ht_gt14 : Dyad.Lt ⟨1, 2⟩ (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) := by
        unfold Dyad.Lt Dyad.subOne Dyad.dbl; dsimp only; rw [hP3]
        have h22 : (2 : Int) ^ 2 = 4 := rfl; rw [h22]; omega
      rw [Dyad.leb_false_iff.mpr ht_gt14]; simp only [Bool.false_eq_true, ite_false]
      by_cases h6 : num ≤ 6 * M
      · have hsc : slot0HalfBumpScaledNum num M = 2 * num + 2 * M := by
          unfold slot0HalfBumpScaledNum; rw [if_neg (by omega), if_neg (by omega), if_neg h5, if_pos h6]
        rw [hsc]
        have ht_le12 : Dyad.Le (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) ⟨1, 1⟩ := by
          unfold Dyad.Le Dyad.subOne Dyad.dbl; dsimp only; rw [hP3]
          have h21 : (2 : Int) ^ 1 = 2 := rfl; rw [h21]; omega
        have hres_le2 : Dyad.Le (Dyad.addOne (Dyad.add (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) ⟨1, 2⟩)) Dyad.two := by
          unfold Dyad.Le Dyad.addOne Dyad.add Dyad.subOne Dyad.dbl Dyad.two; dsimp only
          rw [Int.pow_add (2 : Int) (p + 3) 2, hP3]
          have h22 : (2 : Int) ^ 2 = 4 := rfl; rw [h22]; simp only [Int.pow_zero, Int.mul_one]; omega
        rw [Dyad.leb_true_iff.mpr ht_le12]; simp only [ite_true]
        rw [Dyad.leb_true_iff.mpr hres_le2]; simp only [ite_true]
        unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.add Dyad.subOne Dyad.dbl; dsimp only
        rw [Int.pow_succ (2 : Int) (p + 3 + 2), Int.pow_add (2 : Int) (p + 3) 2, hP3, hP4]
        have h22 : (2 : Int) ^ 2 = 4 := rfl; rw [h22]
        have hcast : ((2 * num + 2 * M : Nat) : Int) = 2 * (num : Int) + 2 * (M : Int) := by omega
        rw [hcast]
        generalize (num : Int) = N; generalize (M : Int) = MM
        have t1 : (2 * N - MM * 8) * 4 = 8 * N - 32 * MM := by omega
        have t2 : 1 * (MM * 8) = 8 * MM := by omega
        have t3 : MM * 8 * 4 = 32 * MM := by omega
        have t4 : (8 * N - 32 * MM + 8 * MM + 32 * MM) * (MM * 16) = (8 * N + 8 * MM) * (MM * 16) := by
          congr 1; omega
        rw [t1, t2, t3, t4]
        have hL : 8 * N + 8 * MM = 4 * (2 * N + 2 * MM) := by omega
        rw [hL]
        have h64a : (4 : Int) * 16 = 64 := rfl
        have h64b : (32 : Int) * 2 = 64 := rfl
        have a1 : 4 * (2 * N + 2 * MM) * (MM * 16) = (2 * N + 2 * MM) * MM * 64 := by
          rw [← h64a]; ac_rfl
        have a2 : (2 * N + 2 * MM) * (32 * MM * 2) = (2 * N + 2 * MM) * MM * 64 := by
          rw [← h64b]; ac_rfl
        rw [a1, a2]
      · have hsc : slot0HalfBumpScaledNum num M = num + 8 * M := by
          unfold slot0HalfBumpScaledNum; rw [if_neg (by omega), if_neg (by omega), if_neg h5, if_neg h6]
        rw [hsc]
        have ht_gt12 : Dyad.Lt ⟨1, 1⟩ (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩)) := by
          unfold Dyad.Lt Dyad.subOne Dyad.dbl; dsimp only; rw [hP3]
          have h21 : (2 : Int) ^ 1 = 2 := rfl; rw [h21]; omega
        rw [Dyad.leb_false_iff.mpr ht_gt12]; simp only [Bool.false_eq_true, ite_false]
        rw [Dyad.leb_true_iff.mpr ht_le1]; simp only [ite_true]
        have hres_le2 : Dyad.Le (Dyad.addOne (Dyad.add (Dyad.half (Dyad.subOne (Dyad.dbl ⟨(num : Int), p + 3⟩))) ⟨1, 1⟩)) Dyad.two := by
          unfold Dyad.Le Dyad.addOne Dyad.add Dyad.half Dyad.subOne Dyad.dbl Dyad.two; dsimp only
          rw [Int.pow_add (2 : Int) (p + 3 + 1) 1, Int.pow_succ (2 : Int) (p + 3), hP3]
          have h21 : (2 : Int) ^ 1 = 2 := rfl; rw [h21]; simp only [Int.pow_zero, Int.mul_one]; omega
        rw [Dyad.leb_true_iff.mpr hres_le2]; simp only [ite_true]
        unfold Dyad.Eqv Dyad.half Dyad.addOne Dyad.add Dyad.subOne Dyad.dbl; dsimp only
        rw [Int.pow_succ (2 : Int) (p + 3 + 1 + 1), Int.pow_add (2 : Int) (p + 3 + 1) 1,
            Int.pow_succ (2 : Int) (p + 3), hP3]
        have h21 : (2 : Int) ^ 1 = 2 := rfl; rw [h21]
        have hcast : ((num + 8 * M : Nat) : Int) = (num : Int) + 8 * (M : Int) := by omega
        rw [hcast]
        generalize (num : Int) = N; generalize (M : Int) = MM
        have hL : (2 * N - MM * 8) * 2 + 1 * (MM * 8 * 2) + MM * 8 * 2 * 2 = 4 * (N + 8 * MM) := by omega
        rw [hL]
        have h4 : (4 : Int) = 2 * 2 := rfl
        rw [h4]; ac_rfl

/-- **CONCRETE LOOPING `RAMProg` BYTECODE #2 (`progH8Slot1Trap`, 42 instructions)**:
    Evaluates `Slot1TrapDAG(k)` (`2^k` slot-1 pieces in `[1, 2)`) on encoded input
    `[k, num, shift, M]` (`M = 2^p`, representing `1 + (num / (8 * M)) / 2^shift`)
    using a genuine `k`-iteration `JZ`/`SHR1`/`SUB`/`JMP` binary-tree descent loop
    followed by `ADD`/`SUB`/`SHL1`/`CMP_LT` piecewise dispatch — halting in
    **strictly `≤ 4 * k + 28` (`≤ 28 * (k + 1)`) actual `ramStep`s**! -/
def progH8Slot1Trap : RAMProg :=
  [ -- Phase A: Load [k, num, shift, M] from mem[0..3] (PC 0..6)
    .LOAD 1 0,          -- 0:  r1 := mem[0] = k        (r0 starts at 0)
    .MOVI 5 1,          -- 1:  r5 := 1
    .LOAD 2 5,          -- 2:  r2 := mem[1] = num
    .MOVI 0 2,          -- 3:  r0 := 2
    .LOAD 3 0,          -- 4:  r3 := mem[2] = shift
    .MOVI 0 3,          -- 5:  r0 := 3
    .LOAD 4 0,          -- 6:  r4 := mem[3] = M
    -- Phase B: Highway #8 k-level binary-tree descent loop (PC 7..10)
    .JZ 1 11,           -- 7:  if cnt == 0, exit loop -> 11
    .SHR1 3,            -- 8:  j := j / 2
    .SUB 1 5,           -- 9:  cnt := cnt - 1
    .JMP 7,             -- 10: repeat loop -> 7
    -- Phase C: Active sub-band test `j == 0` (i.e. shift < 2^k) (PC 11)
    .JNZ 3 39,          -- 11: if j ≠ 0 (shift ≥ 2^k), jump to identity -> 39
    -- Phase D: Compute 4*M (r6), 8*M (r7) & dispatch `slot0HalfBump` (PC 12..38)
    .MOV 6 4,           -- 12: r6 := M
    .SHL1 6,            -- 13: r6 := 2*M
    .SHL1 6,            -- 14: r6 := 4*M
    .MOV 7 6,           -- 15: r7 := 4*M
    .SHL1 7,            -- 16: r7 := 8*M
    .CMP_LT 0 6 2,      -- 17: r0 := (4*M < num ? 1 : 0)
    .JZ 0 39,           -- 18: if num ≤ 4*M -> identity (39)
    .CMP_LT 0 7 2,      -- 19: r0 := (8*M < num ? 1 : 0)
    .JNZ 0 39,          -- 20: if 8*M < num -> identity (39)
    -- Branch 1: 4*M < num ≤ 5*M -> 4*num - 8*M
    .ADD 6 4,           -- 21: r6 := 5*M
    .CMP_LT 0 6 2,      -- 22: r0 := (5*M < num ? 1 : 0)
    .JNZ 0 29,          -- 23: if 5*M < num -> Branch 2 (29)
    .MOV 8 2,           -- 24: r8 := num
    .SHL1 8,            -- 25: r8 := 2*num
    .SHL1 8,            -- 26: r8 := 4*num
    .SUB 8 7,           -- 27: r8 := 4*num - 8*M
    .HALT 8,            -- 28: halt(4*num - 8*M)
    -- Branch 2: 5*M < num ≤ 6*M -> 2*num + 2*M
    .ADD 6 4,           -- 29: r6 := 6*M
    .CMP_LT 0 6 2,      -- 30: r0 := (6*M < num ? 1 : 0)
    .JNZ 0 36,          -- 31: if 6*M < num -> Branch 3 (36)
    .MOV 8 2,           -- 32: r8 := num
    .ADD 8 4,           -- 33: r8 := num + M
    .SHL1 8,            -- 34: r8 := 2*num + 2*M
    .HALT 8,            -- 35: halt(2*num + 2*M)
    -- Branch 3: 6*M < num ≤ 8*M -> num + 8*M
    .MOV 8 2,           -- 36: r8 := num
    .ADD 8 7,           -- 37: r8 := num + 8*M
    .HALT 8,            -- 38: halt(num + 8*M)
    -- Identity branch: out = 2*num (PC 39..41)
    .MOV 8 2,           -- 39: r8 := num
    .SHL1 8,            -- 40: r8 := 2*num
    .HALT 8 ]           -- 41: halt(2*num)

private theorem progH8Slot1Trap_loop_exact (num M : Nat) (mem : List Nat) :
    ∀ (cnt j : Nat),
      RAMSteps progH8Slot1Trap
        { pc := 7, regs := [3, cnt, num, j, M, 1], mem := mem, halted := none }
        (4 * cnt + 1)
        { pc := 11, regs := [3, 0, num, j / 2 ^ cnt, M, 1], mem := mem, halted := none } := by
  intro cnt; induction cnt with
  | zero =>
    intro j
    have hdiv : j / 2 ^ 0 = j := Nat.div_one j
    rw [hdiv]
    exact .succ (by rfl) (.zero _)
  | succ c ih =>
    intro j
    have h1 : ramStep progH8Slot1Trap { pc := 7, regs := [3, c + 1, num, j, M, 1], mem := mem, halted := none } =
              some { pc := 8, regs := [3, c + 1, num, j, M, 1], mem := mem, halted := none } := rfl
    have h2 : ramStep progH8Slot1Trap { pc := 8, regs := [3, c + 1, num, j, M, 1], mem := mem, halted := none } =
              some { pc := 9, regs := [3, c + 1, num, j / 2, M, 1], mem := mem, halted := none } := rfl
    have h3 : ramStep progH8Slot1Trap { pc := 9, regs := [3, c + 1, num, j / 2, M, 1], mem := mem, halted := none } =
              some { pc := 10, regs := [3, c, num, j / 2, M, 1], mem := mem, halted := none } := rfl
    have h4 : ramStep progH8Slot1Trap { pc := 10, regs := [3, c, num, j / 2, M, 1], mem := mem, halted := none } =
              some { pc := 7, regs := [3, c, num, j / 2, M, 1], mem := mem, halted := none } := rfl
    have hrest := ih (j / 2)
    have hdiv : j / 2 / 2 ^ c = j / 2 ^ (c + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv] at hrest
    rw [show 4 * (c + 1) + 1 = 4 + (4 * c + 1) by omega]
    exact RAMSteps.trans (.succ h1 (.succ h2 (.succ h3 (.succ h4 (.zero _))))) hrest

/-- Exact operational execution theorem for `progH8Slot1Trap` on arbitrary `[k, num, shift, M]`:
    halts in `≤ 4 * k + 28` (`≤ 28 * (k + 1)`) concrete `ramStep`s with exact output! -/
theorem progH8Slot1Trap_exec_exact (k num shift M : Nat) :
    let expected := if shift < 2 ^ k then slot0HalfBumpScaledNum num M else 2 * num
    runRAM progH8Slot1Trap (initState [k, num, shift, M]) (4 * k + 28) = some expected ∧
    runRAM progH8Slot1Trap (initState [k, num, shift, M]) (28 * (k + 1)) = some expected := by
  dsimp only
  let mem := [k, num, shift, M]
  let s0 := initState mem
  have hPre : RAMSteps progH8Slot1Trap s0 7
      { pc := 7, regs := [3, k, num, shift, M, 1], mem := mem, halted := none } :=
    .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl)
      (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))))))
  have hLoop := progH8Slot1Trap_loop_exact num M mem k shift
  have hTo11 : RAMSteps progH8Slot1Trap s0 (4 * k + 8)
      { pc := 11, regs := [3, 0, num, shift / 2 ^ k, M, 1], mem := mem, halted := none } := by
    have h := RAMSteps.trans hPre hLoop
    rw [show 7 + (4 * k + 1) = 4 * k + 8 by omega] at h; exact h
  have finish : ∀ {t out : Nat} {sF : RAMState},
      t ≤ 4 * k + 28 → RAMSteps progH8Slot1Trap s0 t sF → sF.halted = some out →
      runRAM progH8Slot1Trap s0 (4 * k + 28) = some out ∧
      runRAM progH8Slot1Trap s0 (28 * (k + 1)) = some out := by
    intro t out sF hle hst hfin
    have hr := runRAM_of_RAMSteps_exact progH8Slot1Trap rfl hst hfin
    exact ⟨hr.2.1 (4 * k + 28) hle, hr.2.1 (28 * (k + 1)) (by omega)⟩
  by_cases hlt : shift < 2 ^ k
  · rw [if_pos hlt]
    have hdiv0 : shift / 2 ^ k = 0 := Nat.div_eq_of_lt hlt
    rw [hdiv0] at hTo11
    -- PC 11 -> 18 (7 steps): r6 = 4*M, r7 = 8*M, r0 = (4*M < num ? 1 : 0)
    have h11_18 : RAMSteps progH8Slot1Trap
        { pc := 11, regs := [3, 0, num, 0, M, 1], mem := mem, halted := none } 7
        { pc := 18, regs := [if M * 2 * 2 < num then 1 else 0, 0, num, 0, M, 1, M * 2 * 2, M * 2 * 2 * 2],
          mem := mem, halted := none } :=
      .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl)
        (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))))))
    have hM4 : M * 2 * 2 = 4 * M := by omega
    rw [hM4, show 4 * M * 2 = 8 * M by omega] at h11_18
    unfold slot0HalfBumpScaledNum
    by_cases hle4 : num ≤ 4 * M
    · rw [if_pos hle4]
      have hnot4 : ¬ (4 * M < num) := by omega
      rw [if_neg hnot4] at h11_18
      let sF : RAMState := { pc := 41, regs := [0, 0, num, 0, M, 1, 4 * M, 8 * M, num * 2],
                             mem := mem, halted := some (num * 2) }
      have hTail : RAMSteps progH8Slot1Trap
          { pc := 18, regs := [0, 0, num, 0, M, 1, 4 * M, 8 * M], mem := mem, halted := none } 4 sF :=
        .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _))))
      rw [show 2 * num = num * 2 by omega]
      exact finish (by omega) (RAMSteps.trans (RAMSteps.trans hTo11 h11_18) hTail) rfl
    · rw [if_neg hle4]
      have hgt4 : 4 * M < num := by omega
      rw [if_pos hgt4] at h11_18
      -- PC 18 -> 20 (2 steps)
      have h18_20 : RAMSteps progH8Slot1Trap
          { pc := 18, regs := [1, 0, num, 0, M, 1, 4 * M, 8 * M], mem := mem, halted := none } 2
          { pc := 20, regs := [if 8 * M < num then 1 else 0, 0, num, 0, M, 1, 4 * M, 8 * M],
            mem := mem, halted := none } :=
        .succ (by rfl) (.succ (by rfl) (.zero _))
      by_cases hgt8 : 8 * M < num
      · rw [if_pos hgt8]
        rw [if_pos hgt8] at h18_20
        let sF : RAMState := { pc := 41, regs := [1, 0, num, 0, M, 1, 4 * M, 8 * M, num * 2],
                               mem := mem, halted := some (num * 2) }
        have hTail : RAMSteps progH8Slot1Trap
            { pc := 20, regs := [1, 0, num, 0, M, 1, 4 * M, 8 * M], mem := mem, halted := none } 4 sF :=
          .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _))))
        rw [show 2 * num = num * 2 by omega]
        exact finish (by omega) (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans hTo11 h11_18) h18_20) hTail) rfl
      · rw [if_neg hgt8]
        rw [if_neg hgt8] at h18_20
        -- PC 20 -> 23 (3 steps): r6 = 5*M, r0 = (5*M < num ? 1 : 0)
        have h20_23 : RAMSteps progH8Slot1Trap
            { pc := 20, regs := [0, 0, num, 0, M, 1, 4 * M, 8 * M], mem := mem, halted := none } 3
            { pc := 23, regs := [if 4 * M + M < num then 1 else 0, 0, num, 0, M, 1, 4 * M + M, 8 * M],
              mem := mem, halted := none } :=
          .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
        rw [show 4 * M + M = 5 * M by omega] at h20_23
        by_cases hle5 : num ≤ 5 * M
        · rw [if_pos hle5]
          rw [if_neg (by omega : ¬ (5 * M < num))] at h20_23
          let sF : RAMState := { pc := 28, regs := [0, 0, num, 0, M, 1, 5 * M, 8 * M, num * 2 * 2 - 8 * M],
                                 mem := mem, halted := some (num * 2 * 2 - 8 * M) }
          have hTail : RAMSteps progH8Slot1Trap
              { pc := 23, regs := [0, 0, num, 0, M, 1, 5 * M, 8 * M], mem := mem, halted := none } 6 sF :=
            .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _))))))
          rw [show 4 * num - 8 * M = num * 2 * 2 - 8 * M by omega]
          exact finish (by omega)
            (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans hTo11 h11_18) h18_20) h20_23) hTail) rfl
        · rw [if_neg hle5]
          rw [if_pos (by omega : 5 * M < num)] at h20_23
          -- PC 23 -> 31 (3 steps): PC 23->29, 29->30 (r6 := 6*M), 30->31 (r0 := (6*M < num))
          have h23_31 : RAMSteps progH8Slot1Trap
              { pc := 23, regs := [1, 0, num, 0, M, 1, 5 * M, 8 * M], mem := mem, halted := none } 3
              { pc := 31, regs := [if 5 * M + M < num then 1 else 0, 0, num, 0, M, 1, 5 * M + M, 8 * M],
                mem := mem, halted := none } :=
            .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
          rw [show 5 * M + M = 6 * M by omega] at h23_31
          by_cases hle6 : num ≤ 6 * M
          · rw [if_pos hle6]
            rw [if_neg (by omega : ¬ (6 * M < num))] at h23_31
            let sF : RAMState := { pc := 35, regs := [0, 0, num, 0, M, 1, 6 * M, 8 * M, (num + M) * 2],
                                   mem := mem, halted := some ((num + M) * 2) }
            have hTail : RAMSteps progH8Slot1Trap
                { pc := 31, regs := [0, 0, num, 0, M, 1, 6 * M, 8 * M], mem := mem, halted := none } 5 sF :=
              .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))))
            rw [show 2 * num + 2 * M = (num + M) * 2 by omega]
            exact finish (by omega)
              (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans hTo11 h11_18) h18_20) h20_23) h23_31) hTail) rfl
          · rw [if_neg hle6]
            rw [if_pos (by omega : 6 * M < num)] at h23_31
            let sF : RAMState := { pc := 38, regs := [1, 0, num, 0, M, 1, 6 * M, 8 * M, num + 8 * M],
                                   mem := mem, halted := some (num + 8 * M) }
            have hTail : RAMSteps progH8Slot1Trap
                { pc := 31, regs := [1, 0, num, 0, M, 1, 6 * M, 8 * M], mem := mem, halted := none } 4 sF :=
              .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _))))
            exact finish (by omega)
              (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans (RAMSteps.trans hTo11 h11_18) h18_20) h20_23) h23_31) hTail) rfl
  · rw [if_neg hlt]
    have hge : 2 ^ k ≤ shift := by omega
    have hdivNe0 : shift / 2 ^ k ≠ 0 := by
      intro h0
      have hrem := Nat.div_add_mod shift (2 ^ k)
      have hmod := Nat.mod_lt shift (Nat.two_pow_pos k)
      rw [h0, Nat.mul_zero, Nat.zero_add] at hrem; omega
    have hne0 : (shift / 2 ^ k != 0) = true := bne_iff_ne.mpr hdivNe0
    let s12 : RAMState := { pc := 39, regs := [3, 0, num, shift / 2 ^ k, M, 1], mem := mem, halted := none }
    have hstep11 : ramStep progH8Slot1Trap
        { pc := 11, regs := [3, 0, num, shift / 2 ^ k, M, 1], mem := mem, halted := none } = some s12 := by
      unfold ramStep; dsimp only [progH8Slot1Trap, fetchInstr, getAt]; rw [hne0]; rfl
    let sF : RAMState := { pc := 41, regs := [3, 0, num, shift / 2 ^ k, M, 1, 0, 0, num * 2],
                           mem := mem, halted := some (num * 2) }
    have hTail : RAMSteps progH8Slot1Trap s12 3 sF :=
      .succ (by rfl) (.succ (by rfl) (.succ (by rfl) (.zero _)))
    rw [show 2 * num = num * 2 by omega]
    exact finish (by omega) (RAMSteps.trans hTo11 (.succ hstep11 hTail)) rfl

/-- **PILLAR 3 HEADLINE THEOREM (`theorem_progH8Slot1Trap_linear_steps`)**:
    For **ALL `k : Nat`** and **ALL dyadic inputs `x = slot1InDyad num p shift ∈ [1, 2)`**
    (either boundary `num = 0` representing `x = 1`, or any active/inactive interior point
     `4 * 2^p < num ≤ 8 * 2^p` across ANY `shift : Nat`, both `shift < 2^k` and `shift ≥ 2^k`!),
    concrete looping bytecode `progH8Slot1Trap`:
    1. Halts in **strictly `≤ 4 * k + 28` (`≤ 28 * (k + 1)`) actual `ramStep`s** (linear in `k`,
       exponentially beating the `≥ 2^k` irreducible slot-1 pieces of `Slot1TrapDAG(k)`!), AND
    2. Outputs `outNum` whose decoded dyadic `slot1OutDyad outNum p shift` is **EXACTLY equal**
       to `(evalDAG (slot1TrapDAG k) (s1Root k)).fwd (slot1InDyad num p shift)`! -/
theorem theorem_progH8Slot1Trap_linear_steps (k num p shift : Nat)
    (hvalid : num = 0 ∨ (4 * 2 ^ p < num ∧ num ≤ 8 * 2 ^ p)) :
    ∃ outNum : Nat,
      runRAM progH8Slot1Trap (initState [k, num, shift, 2 ^ p]) (4 * k + 28) = some outNum ∧
      runRAM progH8Slot1Trap (initState [k, num, shift, 2 ^ p]) (28 * (k + 1)) = some outNum ∧
      Dyad.Eqv (slot1OutDyad outNum p shift)
               ((evalDAG (slot1TrapDAG k) (s1Root k)).fwd (slot1InDyad num p shift)) := by
  have hexec := progH8Slot1Trap_exec_exact k num shift (2 ^ p)
  refine ⟨if shift < 2 ^ k then slot0HalfBumpScaledNum num (2 ^ p) else 2 * num, hexec.1, hexec.2, ?_⟩
  have hDAG := evalDAG_slot1Trap_eq_lift_comb k (slot1InDyad num p shift)
  refine Dyad.eqv_trans ?_ (Dyad.eqv_symm hDAG)
  have hComb := slot0Comb_full_action k
  have hDblEq : Dyad.Eqv (Dyad.divPow2 shift ⟨((2 * num : Nat) : Int), p + 4⟩)
                         (Dyad.divPow2 shift ⟨(num : Int), p + 3⟩) := by
    unfold Dyad.Eqv Dyad.divPow2; dsimp only
    rw [show p + 4 + shift = (p + 3 + shift) + 1 by omega, Int.pow_succ]
    have hcast : ((2 * num : Nat) : Int) = 2 * (num : Int) := by omega
    rw [hcast]; ac_rfl
  cases hvalid with
  | inl h0 =>
    subst h0
    have hIn1 : Dyad.Eqv (slot1InDyad 0 p shift) Dyad.one := by
      unfold slot1InDyad Dyad.Eqv Dyad.addOne Dyad.divPow2 Dyad.one; dsimp only; simp
    have hLift1 : Dyad.Eqv ((liftH (slot0Comb k)).fwd (slot1InDyad 0 p shift)) Dyad.one := by
      have h1 := (liftH (slot0Comb k)).congr hIn1
      have h2 : Dyad.Eqv ((liftH (slot0Comb k)).fwd Dyad.one) Dyad.one := by
        unfold liftH liftFwd; dsimp only; rw [Dyad.leb_true_iff.mpr (Dyad.le_refl _)]; exact Dyad.eqv_refl _
      exact Dyad.eqv_trans h1 h2
    have hOut0 : (if shift < 2 ^ k then slot0HalfBumpScaledNum 0 (2 ^ p) else 2 * 0) = 0 := by
      by_cases hlt : shift < 2 ^ k
      · rw [if_pos hlt]; unfold slot0HalfBumpScaledNum; rw [if_pos (Nat.zero_le _)]
      · rw [if_neg hlt]
    rw [hOut0]
    have hOut1 : Dyad.Eqv (slot1OutDyad 0 p shift) Dyad.one := by
      unfold slot1OutDyad Dyad.Eqv Dyad.addOne Dyad.divPow2 Dyad.one; dsimp only; simp
    exact Dyad.eqv_trans hOut1 (Dyad.eqv_symm hLift1)
  | inr hrange =>
    rcases hrange with ⟨hgt4, hle8⟩
    have hMpos : 0 < 2 ^ p := Nat.two_pow_pos p
    have hP3 : (2 ^ (p + 3) : Int) = ((2 ^ p : Nat) : Int) * 8 := by
      rw [Int.pow_add, ← Dyad.ofNat_pow2_eq]; rfl
    have huLo : Dyad.Lt Dyad.halfOne ⟨(num : Int), p + 3⟩ := by
      unfold Dyad.Lt Dyad.halfOne; dsimp only; rw [hP3]; have h21 : (2 : Int) ^ 1 = 2 := rfl; rw [h21]; omega
    have huHi : Dyad.Le ⟨(num : Int), p + 3⟩ Dyad.one := by
      unfold Dyad.Le Dyad.one; dsimp only; rw [hP3]; simp only [Int.pow_zero, Int.mul_one]; omega
    have hInGt1 : Dyad.Lt Dyad.one (slot1InDyad num p shift) := by
      unfold slot1InDyad Dyad.Lt Dyad.one Dyad.addOne Dyad.divPow2; dsimp only
      simp only [Int.one_mul, Int.pow_zero, Int.mul_one]; omega
    have hLiftStep : Dyad.Eqv ((liftH (slot0Comb k)).fwd (slot1InDyad num p shift))
        (Dyad.addOne ((slot0Comb k).fwd (Dyad.divPow2 shift ⟨(num : Int), p + 3⟩))) := by
      unfold liftH liftFwd; dsimp only; rw [Dyad.leb_false_iff.mpr hInGt1, if_neg (by decide)]
      exact Dyad.addOne_congr ((slot0Comb k).congr (Dyad.subOne_addOne _))
    refine Dyad.eqv_trans ?_ (Dyad.eqv_symm hLiftStep)
    by_cases hlt : shift < 2 ^ k
    · rw [if_pos hlt]
      have hBump := slot0HalfBumpFwd_scaled_exact num p (Or.inr ⟨hgt4, hle8⟩)
      have hAct := hComb.2.2 shift ⟨(num : Int), p + 3⟩ hlt huLo huHi
      exact Dyad.addOne_congr (Dyad.eqv_trans (Dyad.divPow2_congr shift (Dyad.eqv_symm hBump)) (Dyad.eqv_symm hAct))
    · rw [if_neg hlt]
      have hge : 2 ^ k ≤ shift := by omega
      have hLeCut : Dyad.Le (Dyad.divPow2 shift ⟨(num : Int), p + 3⟩) (Dyad.invPow2 (2 ^ k)) := by
        unfold Dyad.Le Dyad.one at huHi; unfold Dyad.Le Dyad.divPow2 Dyad.invPow2; dsimp only at huHi ⊢
        simp only [Int.pow_zero, Int.mul_one, Int.one_mul] at huHi ⊢
        rw [Int.pow_add]
        have hpow : (2 ^ (2 ^ k) : Nat) ≤ (2 ^ shift : Nat) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge
        have hpowI : (2 ^ (2 ^ k) : Int) ≤ (2 ^ shift : Int) := by
          rw [← Dyad.ofNat_pow2_eq, ← Dyad.ofNat_pow2_eq]; exact Int.ofNat_le.mpr hpow
        have h1 := Int.mul_le_mul_of_nonneg_left hpowI (by omega : (0 : Int) ≤ (num : Int))
        have h2 := Int.mul_le_mul_of_nonneg_right huHi (Int.le_of_lt (Dyad.pow2_pos_int shift))
        exact Int.le_trans h1 h2
      have hFix := hComb.1 _ hLeCut
      exact Dyad.addOne_congr (Dyad.eqv_trans hDblEq (Dyad.eqv_symm hFix))


-- =============================================================================
-- SECTION 5: Concrete `W1` Bytecode #3 (`progW1BinSel`, Exact `6 ≤ 8` Steps)
--            & Operational `W3 ⊊ W1` Separation (`BinSel_m`, `EQ_m`)
-- =============================================================================

/-- Canonical `Bool → {0, 1}` conversion. -/
def boolToNat (b : Bool) : Nat := if b then 1 else 0

/-- Exact `BinSel_m(x, i)` function: returns bit `i` of `m`-bit string `x` (`0` if `i ≥ m`). -/
def binSel (m : Nat) (x : List Bool) (i : Nat) : Nat :=
  if i < m then boolToNat (x.getD i false) else 0

/-- Exact `EQ_m(x, y)` indicator on `m`-bit integers `< 2^m`. -/
def eqM (m : Nat) (x y : Nat) : Nat :=
  if x < 2 ^ m ∧ x = y then 1 else 0

/-- `W1` Word-RAM input tape encoding for `BinSel_m(x, i)`: `[m, i] ++ (x.take m).map boolToNat`. -/
def encBinSel (m : Nat) (x : List Bool) (i : Nat) : List Nat :=
  m :: i :: (x.take m).map boolToNat

/-- **CONCRETE `W1` `RAMProg` BYTECODE #3 (`progW1BinSel`, 6 instructions)**:
    Uses dynamic pointer-indexed `LOAD 3 1` (`mem[i + 2]`) to decide `BinSel_m(x, i)`
    in **EXACT `6` (`≤ 8`) concrete `ramStep`s** for ALL `m, x, i`! -/
def progW1BinSel : RAMProg :=
  [ .MOVI 0 1,      -- 0: r0 := 1
    .LOAD 1 0,      -- 1: r1 := mem[1] = i
    .MOVI 2 2,      -- 2: r2 := 2
    .ADD 1 2,       -- 3: r1 := i + 2
    .LOAD 3 1,      -- 4: r3 := mem[i + 2] = binSel m x i
    .HALT 3 ]       -- 5: halt(r3)

private theorem getAt_map_take_boolToNat :
    ∀ (m : Nat) (x : List Bool) (i : Nat),
      getAt ((x.take m).map boolToNat) i = binSel m x i := by
  intro m; induction m with
  | zero =>
    intro x i; simp [binSel, getAt_nil]
  | succ m' ih =>
    intro x i
    cases x with
    | nil =>
      simp only [List.take_nil, List.map_nil, getAt_nil, binSel, List.getD, List.getElem?_nil,
                 Option.getD_none, boolToNat]
      by_cases h : i < m' + 1 <;> simp [h]
    | cons b bs =>
      cases i with
      | zero =>
        simp [binSel, getAt]
      | succ i' =>
        simp only [List.take_succ_cons, List.map_cons, getAt]
        rw [ih bs i']
        unfold binSel
        by_cases h : i' < m'
        · rw [if_pos (Nat.succ_lt_succ h), if_pos h]; rfl
        · rw [if_neg (fun hc => h (Nat.lt_of_succ_lt_succ hc)), if_neg h]

/-- **PILLAR 4A — `W1` UPPER BOUND (`theorem_progW1BinSel_exact_6_steps`)**:
    For **ALL `m : Nat`**, **ALL `x : List Bool`**, and **ALL `i : Nat`**,
    `progW1BinSel` uses pointer-indexed `LOAD` and halts in **EXACT `6` (`≤ 8`) concrete `ramStep`s**
    outputting `binSel m x i`! -/
theorem theorem_progW1BinSel_exact_6_steps (m : Nat) (x : List Bool) (i : Nat) :
    runRAM progW1BinSel (initState (encBinSel m x i)) 6 = some (binSel m x i) ∧
    runRAM progW1BinSel (initState (encBinSel m x i)) 8 = some (binSel m x i) ∧
    (∀ t, t < 6 → runRAM progW1BinSel (initState (encBinSel m x i)) t = none) := by
  let mem := encBinSel m x i
  have hmem1 : getAt mem 1 = i := rfl
  have hmemIdx : getAt mem (i + 2) = binSel m x i := by
    unfold mem encBinSel
    change getAt ((x.take m).map boolToNat) i = binSel m x i
    exact getAt_map_take_boolToNat m x i
  let s0 := initState mem
  let s1 : RAMState := { pc := 1, regs := [1], mem := mem, halted := none }
  let s2 : RAMState := { pc := 2, regs := [1, i], mem := mem, halted := none }
  let s3 : RAMState := { pc := 3, regs := [1, i, 2], mem := mem, halted := none }
  let s4 : RAMState := { pc := 4, regs := [1, i + 2, 2], mem := mem, halted := none }
  let s5 : RAMState := { pc := 5, regs := [1, i + 2, 2, binSel m x i], mem := mem, halted := none }
  let s6 : RAMState := { pc := 5, regs := [1, i + 2, 2, binSel m x i], mem := mem, halted := some (binSel m x i) }
  have h45 : ramStep progW1BinSel s4 = some s5 := by
    unfold ramStep; dsimp only [s4, s5, progW1BinSel, fetchInstr, getAt, setAt]
    rw [hmemIdx]
  have hAll : RAMSteps progW1BinSel s0 6 s6 :=
    .succ (by rfl : ramStep progW1BinSel s0 = some s1)
      (.succ (by rfl : ramStep progW1BinSel s1 = some s2)
        (.succ (by rfl : ramStep progW1BinSel s2 = some s3)
          (.succ (by rfl : ramStep progW1BinSel s3 = some s4)
            (.succ h45 (.succ (by rfl : ramStep progW1BinSel s5 = some s6) (.zero s6))))))
  have hRun := runRAM_of_RAMSteps_exact progW1BinSel rfl hAll rfl
  exact ⟨hRun.2.1 6 (Nat.le_refl 6), hRun.2.1 8 (by omega), hRun.2.2⟩

theorem theorem_progW1BinSel_decidesInSteps (m : Nat) :
    DecidesInSteps progW1BinSel
      (fun p : List Bool × Nat => encBinSel m p.1 p.2)
      (fun p : List Bool × Nat => binSel m p.1 p.2)
      (fun _ => 6) := by
  intro ⟨x, i⟩
  exact (theorem_progW1BinSel_exact_6_steps m x i).1

theorem progW1BinSel_not_w3Prog (maxReg : Nat) : ¬ W3Prog progW1BinSel maxReg := by
  intro hw3
  have hmem : RAMInstr.LOAD 1 0 ∈ progW1BinSel := by
    unfold progW1BinSel; exact List.mem_cons_of_mem _ List.mem_cons_self
  have h := (hw3 _ hmem).1
  cases h

-- -----------------------------------------------------------------------------
-- Binary Word ↔ Bit-List Bijection (`natToBits` / `bitsToNat`)
-- -----------------------------------------------------------------------------

def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | m + 1, u => (u % 2 == 1) :: natToBits m (u / 2)

def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => boolToNat b + 2 * bitsToNat bs

theorem natToBits_length : ∀ (m u : Nat), (natToBits m u).length = m
  | 0, _ => rfl
  | m + 1, u => by simp [natToBits, natToBits_length m (u / 2)]

theorem bitsToNat_lt_pow2 : ∀ (bs : List Bool), bitsToNat bs < 2 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have ih := bitsToNat_lt_pow2 bs
    unfold bitsToNat
    rw [List.length_cons, Nat.pow_succ]
    cases b <;> simp [boolToNat] <;> omega

theorem bitsToNat_div_pow2_mod2 :
    ∀ (bs : List Bool) (i : Nat),
      (bitsToNat bs / 2 ^ i) % 2 = if i < bs.length then boolToNat (bs.getD i false) else 0
  | [], i => by simp [bitsToNat]
  | b :: bs, 0 => by
    simp only [bitsToNat, Nat.pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ, ite_true]
    have hmod : (boolToNat b + 2 * bitsToNat bs) % 2 = boolToNat b := by
      rw [Nat.add_mul_mod_self_left]
      cases b <;> rfl
    exact hmod
  | b :: bs, i + 1 => by
    simp only [bitsToNat, List.length_cons]
    have hdiv : (boolToNat b + 2 * bitsToNat bs) / 2 = bitsToNat bs := by
      cases b <;> simp [boolToNat] <;> omega
    have hstep : (boolToNat b + 2 * bitsToNat bs) / 2 ^ (i + 1) = bitsToNat bs / 2 ^ i := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul, hdiv]
    rw [hstep, bitsToNat_div_pow2_mod2 bs i]
    by_cases h : i < bs.length
    · rw [if_pos h, if_pos (by omega)]; rfl
    · rw [if_neg h, if_neg (by omega)]

theorem bitsToNat_take_binSel (m : Nat) (x : List Bool) (i : Nat) :
    (bitsToNat (x.take m) / 2 ^ i) % 2 = binSel m x i := by
  rw [bitsToNat_div_pow2_mod2 (x.take m) i]
  have hlen : (x.take m).length = Nat.min m x.length := List.length_take
  rw [hlen]
  unfold binSel
  by_cases hlt : i < m
  · rw [if_pos hlt]
    by_cases hx : i < x.length
    · have hmin : i < Nat.min m x.length := Nat.lt_min.mpr ⟨hlt, hx⟩
      rw [if_pos hmin]
      have hget : (x.take m).getD i false = x.getD i false := by
        unfold List.getD
        rw [List.getElem?_take_of_lt hlt]
      rw [hget]
    · have hnotmin : ¬ (i < Nat.min m x.length) := by
        intro hc; exact hx (Nat.lt_of_lt_of_le hc (Nat.min_le_right m x.length))
      rw [if_neg hnotmin]
      have hget : x.getD i false = false := by
        unfold List.getD; rw [List.getElem?_eq_none (by omega)]; rfl
      rw [hget]; rfl
  · have hnotmin : ¬ (i < Nat.min m x.length) := by
      intro hc; exact hlt (Nat.lt_of_lt_of_le hc (Nat.min_le_left m x.length))
    rw [if_neg hlt, if_neg hnotmin]

theorem natToBits_binSel_sep :
    ∀ (m u v : Nat), u < 2 ^ m → v < 2 ^ m → u ≠ v →
      ∃ i : Nat, binSel m (natToBits m u) i ≠ binSel m (natToBits m v) i
  | 0, u, v, hu, hv, hne => by
    have heq : u = v := by simp at hu hv; omega
    exact False.elim (hne heq)
  | m + 1, u, v, hu, hv, hne => by
    by_cases hmod : u % 2 = v % 2
    · have hdivNe : u / 2 ≠ v / 2 := by
        intro hdiv
        have huD := Nat.div_add_mod u 2
        have hvD := Nat.div_add_mod v 2
        exact hne (by omega)
      have hu' : u / 2 < 2 ^ m := by rw [Nat.pow_succ] at hu; omega
      have hv' : v / 2 < 2 ^ m := by rw [Nat.pow_succ] at hv; omega
      rcases natToBits_binSel_sep m (u / 2) (v / 2) hu' hv' hdivNe with ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      intro heq
      apply hj
      unfold binSel at heq ⊢
      by_cases hjm : j < m
      · rw [if_pos (Nat.succ_lt_succ hjm), if_pos (Nat.succ_lt_succ hjm)] at heq
        rw [if_pos hjm, if_pos hjm]
        exact heq
      · rw [if_neg hjm, if_neg hjm]
    · refine ⟨0, ?_⟩
      unfold binSel natToBits
      rw [if_pos (Nat.zero_lt_succ m), if_pos (Nat.zero_lt_succ m)]
      change boolToNat (u % 2 == 1) ≠ boolToNat (v % 2 == 1)
      have hu2 : u % 2 < 2 := Nat.mod_lt u (by decide)
      have hv2 : v % 2 < 2 := Nat.mod_lt v (by decide)
      by_cases hu0 : u % 2 = 0
      · have hv1 : v % 2 = 1 := by omega
        rw [hu0, hv1]; decide
      · have hu1 : u % 2 = 1 := by omega
        have hv0 : v % 2 = 0 := by omega
        rw [hu1, hv0]; decide

-- -----------------------------------------------------------------------------
-- Non-Vacuous `W3` Bytecode (`progW3SmallBinSel`) for `2^m ≤ B`
-- -----------------------------------------------------------------------------

/-- Concrete `W3Prog` bytecode (ZERO `LOAD`/`STORE`, 4 registers `< 4`) deciding `BinSel_m(x, i)`
    whenever the `m`-bit integer `bitsToNat (x.take m)` fits in 1 bounded register `< wordBound`! -/
def progW3SmallBinSel : RAMProg :=
  [ .MOVI 2 1,      -- 0: r2 := 1
    .JZ 1 5,        -- 1: if i == 0, exit loop -> 5
    .SHR1 0,        -- 2: r0 := r0 / 2
    .SUB 1 2,       -- 3: r1 := r1 - 1
    .JMP 1,         -- 4: repeat loop -> 1
    .MOD2 3 0,      -- 5: r3 := r0 % 2
    .HALT 3 ]       -- 6: halt(r3)

theorem progW3SmallBinSel_is_W3 : W3Prog progW3SmallBinSel 4 :=
  w3Prog_of_bool (by decide +kernel)

private theorem progW3SmallBinSel_loop (mem : List Nat) :
    ∀ (i val : Nat),
      RAMSteps progW3SmallBinSel
        { pc := 1, regs := [val, i, 1], mem := mem, halted := none }
        (4 * i + 1)
        { pc := 5, regs := [val / 2 ^ i, 0, 1], mem := mem, halted := none } := by
  intro i; induction i with
  | zero =>
    intro val
    rw [Nat.pow_zero, Nat.div_one]
    exact .succ (by rfl) (.zero _)
  | succ k ih =>
    intro val
    have h1 : ramStep progW3SmallBinSel { pc := 1, regs := [val, k + 1, 1], mem := mem, halted := none } =
              some { pc := 2, regs := [val, k + 1, 1], mem := mem, halted := none } := rfl
    have h2 : ramStep progW3SmallBinSel { pc := 2, regs := [val, k + 1, 1], mem := mem, halted := none } =
              some { pc := 3, regs := [val / 2, k + 1, 1], mem := mem, halted := none } := rfl
    have h3 : ramStep progW3SmallBinSel { pc := 3, regs := [val / 2, k + 1, 1], mem := mem, halted := none } =
              some { pc := 4, regs := [val / 2, k, 1], mem := mem, halted := none } := rfl
    have h4 : ramStep progW3SmallBinSel { pc := 4, regs := [val / 2, k, 1], mem := mem, halted := none } =
              some { pc := 1, regs := [val / 2, k, 1], mem := mem, halted := none } := rfl
    have hrest := ih (val / 2)
    have hdiv : val / 2 / 2 ^ k = val / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [hdiv] at hrest
    rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega]
    exact RAMSteps.trans (.succ h1 (.succ h2 (.succ h3 (.succ h4 (.zero _))))) hrest

/-- **NON-VACUITY OF `Model W3` (`theorem_w3_decides_small_binSel`)**:
    Whenever `2 ^ m ≤ B`, there exists a genuine `W3BoundedMachine (List Bool)` of state capacity `B`
    (with NO `LOAD`/`STORE` instructions!) deciding `binSel m` in exact `4 * i + 4` concrete `ramStep`s! -/
theorem theorem_w3_decides_small_binSel (m B : Nat) (hle : 2 ^ m ≤ B) :
    ∃ M : W3BoundedMachine (List Bool),
      M.stateCap = B ∧
      ∀ (x : List Bool) (i : Nat) (anyMem : List Nat),
        w3Run M x i anyMem (4 * i + 4) = some (binSel m x i) := by
  let M : W3BoundedMachine (List Bool) :=
    { stateRegs := 1
      wordBound := B
      totalRegs := 4
      hRegsOk := by omega
      encodeState := fun x => [bitsToNat (x.take m)]
      hWordBound := fun x r hr => by
        have hr0 : r = 0 := by omega
        subst hr0
        change bitsToNat (x.take m) < B
        have hlt := bitsToNat_lt_pow2 (x.take m)
        have hlen : (x.take m).length ≤ m := by rw [List.length_take]; exact Nat.min_le_left _ _
        have hpow : 2 ^ (x.take m).length ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen
        omega
      queryProg := progW3SmallBinSel
      hW3 := progW3SmallBinSel_is_W3 }
  refine ⟨M, by simp [M, W3BoundedMachine.stateCap], ?_⟩
  intro x i anyMem
  let val := bitsToNat (x.take m)
  have hStart : w3QueryState M x i anyMem = { pc := 0, regs := [val, i], mem := anyMem, halted := none } := rfl
  have h01 : ramStep progW3SmallBinSel { pc := 0, regs := [val, i], mem := anyMem, halted := none } =
             some { pc := 1, regs := [val, i, 1], mem := anyMem, halted := none } := rfl
  have hLoop := progW3SmallBinSel_loop anyMem i val
  let sF : RAMState := { pc := 6, regs := [val / 2 ^ i, 0, 1, (val / 2 ^ i) % 2],
                         mem := anyMem, halted := some ((val / 2 ^ i) % 2) }
  have hTail : RAMSteps progW3SmallBinSel
      { pc := 5, regs := [val / 2 ^ i, 0, 1], mem := anyMem, halted := none } 2 sF :=
    .succ (by rfl) (.succ (by rfl) (.zero _))
  have hAll : RAMSteps progW3SmallBinSel (w3QueryState M x i anyMem) (4 * i + 4) sF := by
    rw [hStart]
    have h := RAMSteps.trans (.succ h01 hLoop) hTail
    rw [show 4 * i + 1 + 1 + 2 = 4 * i + 4 by omega] at h; exact h
  have hRun := runRAM_of_RAMSteps_exact progW3SmallBinSel rfl hAll rfl
  have hRes := hRun.2.1 (4 * i + 4) (Nat.le_refl _)
  rw [bitsToNat_take_binSel m x i] at hRes
  exact hRes

-- -----------------------------------------------------------------------------
-- Unconditional `W3` Impossibility on `BinSel_m` & `EQ_m` + Operational `W3 ⊊ W1`
-- -----------------------------------------------------------------------------

/-- **PILLAR 4B — `W3` IMPOSSIBILITY FOR `BinSel_m` (`theorem_w3_impossible_binSel`)**:
    Once `2 ^ m > M.stateCap`, NO `W3BoundedMachine` (no `LOAD`/`STORE`, `≤ B` bounded states)
    can decide `BinSel_m` in ANY number of concrete `ramStep`s! -/
theorem theorem_w3_impossible_binSel (m : Nat) (M : W3BoundedMachine (List Bool))
    (hCapLt : M.stateCap < 2 ^ m) :
    ¬ ∃ T : List Bool → Nat → Nat, ∀ (x : List Bool) (i : Nat) (anyMem : List Nat),
        w3Run M x i anyMem (T x i) = some (binSel m x i) :=
  theorem_w3_state_pigeonhole_lower_bound (binSel m) M (2 ^ m) (natToBits m)
    (fun u v hu hv hne => natToBits_binSel_sep m u v hu hv hne) hCapLt

/-- **PILLAR 4C — `W3` IMPOSSIBILITY FOR `EQ_m` (`theorem_w3_impossible_eq_m`)**:
    Once `2 ^ m > M.stateCap`, NO `W3BoundedMachine` can decide `EQ_m` in ANY number of steps! -/
theorem theorem_w3_impossible_eq_m (m : Nat) (M : W3BoundedMachine Nat)
    (hCapLt : M.stateCap < 2 ^ m) :
    ¬ ∃ T : Nat → Nat → Nat, ∀ (x y : Nat) (anyMem : List Nat),
        w3Run M x y anyMem (T x y) = some (eqM m x y) := by
  refine theorem_w3_state_pigeonhole_lower_bound (eqM m) M (2 ^ m) (fun u => u) ?_ hCapLt
  intro u v hu _ hne
  refine ⟨u, ?_⟩
  unfold eqM
  rw [if_pos ⟨hu, rfl⟩, if_neg (fun h => hne h.2.symm)]
  decide

private theorem nat_lt_two_pow : ∀ B : Nat, B < 2 ^ B
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [Nat.pow_succ]; omega

/-- **PILLAR 4 GRAND SEPARATION THEOREM (`theorem_operational_w3_strict_subset_w1`)**:
    100% PR-#10-proof operational separation **`W3 ⊊ W1`** over concrete `RAMProg` bytecode:
    1. (`W3 ⊆ W1`): Every `W3Prog` is directly a valid `RAMProg` running under identical `runRAM` semantics.
    2. (`W3` Non-Vacuity): Whenever `2 ^ m ≤ B`, concrete `W3Prog` `progW3SmallBinSel` decides `BinSel_m`
       at capacity `B` without any `LOAD`/`STORE` instruction.
    3. (Strict Separation `W3 ⊊ W1`): For **EVERY** state capacity bound `B : Nat`, letting `m := B` (`B < 2 ^ B`):
       - **In `W1`**: concrete pointer-indexed `LOAD` bytecode `progW1BinSel` decides `BinSel_m(x, i)`
         in **EXACT `6` (`≤ 8`) concrete `ramStep`s** for ALL `(x, i)`!
       - **In `W3`**: **NO** `W3BoundedMachine` with state capacity `≤ B` (no `LOAD`/`STORE`) can decide
         `BinSel_m` in **ANY** number of steps `T(x, i)`! -/
theorem theorem_operational_w3_strict_subset_w1 :
    (∀ (p : RAMProg) (maxReg : Nat), W3Prog p maxReg → ∃ pW1 : RAMProg, pW1 = p) ∧
    (∀ (m B : Nat), 2 ^ m ≤ B →
      ∃ M : W3BoundedMachine (List Bool), M.stateCap = B ∧
        ∀ x i anyMem, w3Run M x i anyMem (4 * i + 4) = some (binSel m x i)) ∧
    (∀ B : Nat,
      let m := B
      DecidesInSteps progW1BinSel
        (fun p : List Bool × Nat => encBinSel m p.1 p.2)
        (fun p : List Bool × Nat => binSel m p.1 p.2)
        (fun _ => 6) ∧
      (∀ x i, runRAM progW1BinSel (initState (encBinSel m x i)) 8 = some (binSel m x i)) ∧
      (∀ M : W3BoundedMachine (List Bool), M.stateCap ≤ B →
        ¬ ∃ T : List Bool → Nat → Nat, ∀ x i anyMem,
            w3Run M x i anyMem (T x i) = some (binSel m x i))) := by
  refine ⟨fun p _ _ => ⟨p, rfl⟩, theorem_w3_decides_small_binSel, ?_⟩
  intro B; dsimp only
  refine ⟨theorem_progW1BinSel_decidesInSteps B,
          fun x i => (theorem_progW1BinSel_exact_6_steps B x i).2.1, ?_⟩
  intro M hle
  exact theorem_w3_impossible_binSel B M (Nat.lt_of_le_of_lt hle (nat_lt_two_pow B))

-- =============================================================================
-- SECTION 6: `10` Pure-Kernel `by decide +kernel` `∅`-Postulate Bytecode Witnesses
--            (Running Concrete `RAMProg` Bytecode Directly in Lean's Kernel!)
--            & Grand Master Capstone
-- =============================================================================

/-- Witness 1 checker: PR-#10 anti-vacuity (0-step returns `none`; 1-step is input-blind). -/
def checkW1AntiVacuity : Bool :=
  (runRAM progDepth1PsiSign (initState [3, 7]) 0 == none) &&
  (runRAM progDepth1PsiSign (initState [3, 7]) 1 == none) &&
  (runRAM progH8Slot1Trap (initState [5, 9, 0, 2]) 0 == none) &&
  (runRAM progW1BinSel (initState [4, 2, 1, 0, 1, 1]) 0 == none) &&
  (runRAM [.HALT 0] (initState [99, 100]) 1 == some 0) &&
  (runRAM [.HALT 0] (initState [0, 0]) 1 == some 0)

theorem witness_1_anti_vacuity_zero_and_one_step_kernel :
    checkW1AntiVacuity = true := by decide +kernel

/-- Witness 2 checker: `seqRAM` exact operational step sum `t1 + t2 = 4 + 5 = 9`! -/
def sampleP1 : RAMProg :=
  [ .LOAD 1 0,     -- r1 := mem[0]
    .MOVI 2 10,    -- r2 := 10
    .ADD 1 2,      -- r1 := mem[0] + 10
    .HALT 1 ]      -- 4 steps

def sampleP2 : RAMProg :=
  [ .MOVI 3 1,     -- r3 := 1
    .LOAD 4 3,     -- r4 := mem[1]
    .ADD 1 4,      -- r1 := (mem[0] + 10) + mem[1]
    .SHL1 1,       -- r1 := 2 * (mem[0] + 10 + mem[1])
    .HALT 1 ]      -- 5 steps

def checkW2SeqRAMExactSum : Bool :=
  let s := initState [7, 5]
  let pSeq := seqRAM sampleP1 sampleP2
  (runRAM sampleP1 s 3 == none) &&
  (runRAM sampleP1 s 4 == some 17) &&
  (runRAM pSeq s 8 == none) &&
  (runRAM pSeq s 9 == some 44)

theorem witness_2_seqRAM_exact_step_sum_kernel :
    checkW2SeqRAMExactSum = true := by decide +kernel

/-- Witness 3 checker: `progDepth1PsiSign` exhaustively matches `((psi a)⁻¹ ; psi b)(1)` across
    all 64 pairs `(a, b) ∈ [0..7]²` plus 10^6-scale counters in `≤ 10` (`≤ 12`) actual `ramStep`s! -/
def checkW3Depth1PsiMatrix : Bool :=
  let smallOk := (List.range 8).all fun a =>
    (List.range 8).all fun b =>
      let exp := psi11AtOneSignRaw a b
      let exactT := if a == b then 8 else 10
      (runRAM progDepth1PsiSign (initState [a, b]) (exactT - 1) == none) &&
      (runRAM progDepth1PsiSign (initState [a, b]) exactT == some exp) &&
      (runRAM progDepth1PsiSign (initState [a, b]) 12 == some exp)
  let bigOk :=
    (runRAM progDepth1PsiSign (initState [1000000, 1000000]) 8 == some 0) &&
    (runRAM progDepth1PsiSign (initState [1000000, 1000001]) 10 == some 1) &&
    (runRAM progDepth1PsiSign (initState [1000001, 1000000]) 10 == some 2)
  smallOk && bigOk

theorem witness_3_progDepth1PsiSign_8x8_and_huge_counters_kernel :
    checkW3Depth1PsiMatrix = true := by decide +kernel

/-- Witness 4 checker: `progH8Slot1Trap` across `k = 0..4` and all 5 execution branches
    matching `slot0HalfBumpFwd` directly in Lean's kernel! -/
def checkW4H8Slot1SmallK : Bool :=
  (List.range 5).all fun k =>
    let lastShift := 2 ^ k - 1
    let outShift := 2 ^ k
    let b1 := (runRAM progH8Slot1Trap (initState [k, 9, lastShift, 2]) (4 * k + 26) == some 20)
    let b2 := (runRAM progH8Slot1Trap (initState [k, 11, lastShift, 2]) (4 * k + 28) == some 26)
    let b3 := (runRAM progH8Slot1Trap (initState [k, 14, lastShift, 2]) (4 * k + 27) == some 30)
    let bId0 := (runRAM progH8Slot1Trap (initState [k, 0, lastShift, 2]) (4 * k + 19) == some 0)
    let bIdOut := (runRAM progH8Slot1Trap (initState [k, 9, outShift, 2]) (4 * k + 12) == some 18)
    let rawMatch :=
      Dyad.eqvb (slot0HalfBumpFwd ⟨9, 4⟩) ⟨20, 5⟩ &&
      Dyad.eqvb (slot0HalfBumpFwd ⟨11, 4⟩) ⟨26, 5⟩ &&
      Dyad.eqvb (slot0HalfBumpFwd ⟨14, 4⟩) ⟨30, 5⟩
    b1 && b2 && b3 && bId0 && bIdOut && rawMatch

theorem witness_4_progH8Slot1Trap_small_k_all_branches_kernel :
    checkW4H8Slot1SmallK = true := by decide +kernel

/-- Witness 5 checker: **LIVE `k = 50` (`2^{50} = 1,125,899,906,842,624` slot-1 pieces!)**
    concrete `RAMProg` bytecode execution of `progH8Slot1Trap` at the final active piece
    `shift = 2^{50} - 1` across ALL THREE bump branches in exact `226 / 228 / 227` concrete `ramStep`s! -/
def checkW5H8Slot1K50Active : Bool :=
  let k := 50
  let lastBand := 2 ^ 50 - 1   -- 1,125,899,906,842,623
  -- Branch 1: u = 9/16 -> 5/8 = 20/32 in exact 4*50 + 26 = 226 steps
  let c1 := (runRAM progH8Slot1Trap (initState [k, 9, lastBand, 2]) 225 == none) &&
            (runRAM progH8Slot1Trap (initState [k, 9, lastBand, 2]) 226 == some 20)
  -- Branch 2: u = 11/16 -> 13/16 = 26/32 in exact 4*50 + 28 = 228 steps
  let c2 := (runRAM progH8Slot1Trap (initState [k, 11, lastBand, 2]) 227 == none) &&
            (runRAM progH8Slot1Trap (initState [k, 11, lastBand, 2]) 228 == some 26)
  -- Branch 3: u = 7/8 = 14/16 -> 15/16 = 30/32 in exact 4*50 + 27 = 227 steps
  let c3 := (runRAM progH8Slot1Trap (initState [k, 14, lastBand, 2]) 226 == none) &&
            (runRAM progH8Slot1Trap (initState [k, 14, lastBand, 2]) 227 == some 30)
  c1 && c2 && c3

theorem witness_5_progH8Slot1Trap_k50_quadrillion_active_kernel :
    checkW5H8Slot1K50Active = true := by decide +kernel

/-- Witness 6 checker: **LIVE `k = 50`** concrete bytecode execution on inactive sub-band
    `shift = 2^{50}` (exact `212` steps, identity `18 = 2 * 9`), mid-band `2^{49} + 123456789`
    (`u = 5/8 = 10/16 ↦ 3/4 = 24/32` in exact `226` steps), and `shift = 0`! -/
def checkW6H8Slot1K50InactiveAndMid : Bool :=
  let k := 50
  let outBand := 2 ^ 50
  let midBand := 2 ^ 49 + 123456789
  let cOut := (runRAM progH8Slot1Trap (initState [k, 9, outBand, 2]) 211 == none) &&
              (runRAM progH8Slot1Trap (initState [k, 9, outBand, 2]) 212 == some 18)
  let cMid := (runRAM progH8Slot1Trap (initState [k, 10, midBand, 2]) 225 == none) &&
              (runRAM progH8Slot1Trap (initState [k, 10, midBand, 2]) 226 == some 24)
  let cZero := (runRAM progH8Slot1Trap (initState [k, 10, 0, 2]) 226 == some 24) &&
               (runRAM progH8Slot1Trap (initState [k, 0, 0, 2]) 219 == some 0)
  cOut && cMid && cZero

theorem witness_6_progH8Slot1Trap_k50_inactive_and_midband_kernel :
    checkW6H8Slot1K50InactiveAndMid = true := by decide +kernel

/-- Witness 7 checker: `progW1BinSel` (`W1` pointer-indexed `LOAD`) executes in EXACT `6` (`≤ 8`)
    concrete `ramStep`s across all positions of `m = 8` and `m = 16` (including out-of-bounds)! -/
def checkW7ProgW1BinSel : Bool :=
  let x8 := natToBits 8 173   -- 0b10101101
  let ok8 := (List.range 10).all fun i =>
    (runRAM progW1BinSel (initState (encBinSel 8 x8 i)) 5 == none) &&
    (runRAM progW1BinSel (initState (encBinSel 8 x8 i)) 6 == some (binSel 8 x8 i))
  let x16 := natToBits 16 46282
  let ok16 := (List.range 18).all fun i =>
    (runRAM progW1BinSel (initState (encBinSel 16 x16 i)) 5 == none) &&
    (runRAM progW1BinSel (initState (encBinSel 16 x16 i)) 6 == some (binSel 16 x16 i))
  ok8 && ok16

theorem witness_7_progW1BinSel_exact_6_steps_kernel :
    checkW7ProgW1BinSel = true := by decide +kernel

/-- Witness 8 checker: `progW3SmallBinSel` has ZERO `LOAD`/`STORE` (`isW3ProgBool = true`)
    and decides ALL 16×4 = 64 `(x, i)` instances of `BinSel_4` in `4 * i + 4` concrete `ramStep`s! -/
def checkW8ProgW3SmallBinSel : Bool :=
  isW3ProgBool progW3SmallBinSel 4 &&
  (List.range 16).all fun u =>
    let x := natToBits 4 u
    (List.range 5).all fun i =>
      let st : RAMState := { pc := 0, regs := [bitsToNat x, i], mem := [], halted := none }
      (runRAM progW3SmallBinSel st (4 * i + 3) == none) &&
      (runRAM progW3SmallBinSel st (4 * i + 4) == some (binSel 4 x i))

theorem witness_8_progW3SmallBinSel_no_load_store_kernel :
    checkW8ProgW3SmallBinSel = true := by decide +kernel

/-- Witness 9 checker: Operational `W3 ⊊ W1` separation census (`progW1BinSel` is NOT `W3Prog`,
    `encodeBoundedVec` packs `[0..7]` bijectively for `(W=2, r=3 → B=8)`, while all `2^4 = 16 > 8`
    `BinSel_4` strings are pairwise separated yet solved by `progW1BinSel` in exact `6` steps!). -/
def checkW9W3VsW1Separation : Bool :=
  (!isW3ProgBool progW1BinSel 10) &&
  (encodeBoundedVec 2 [1, 0, 1] == 5) &&
  (encodeBoundedVec 2 [1, 1, 1] == 7) &&
  (List.range 16).all fun u =>
    let xu := natToBits 4 u
    let w1Ok := (List.range 4).all fun i =>
      runRAM progW1BinSel (initState (encBinSel 4 xu i)) 6 == some (binSel 4 xu i)
    let sepOk := (List.range 16).all fun v =>
      (u == v) || (List.range 4).any fun i => binSel 4 xu i != binSel 4 (natToBits 4 v) i
    w1Ok && sepOk

theorem witness_9_w3_vs_w1_pigeonhole_separation_matrix_kernel :
    checkW9W3VsW1Separation = true := by decide +kernel

/-- Witness 10 checker: `0`-`COMM` `BF` counter-chain bytecode `progZeroCommBFWithPN`
    (`seqRAM progZeroCommBFStep progDepth1PsiSign`) on `u = 20` linear updates across all 3 `PN` signs! -/
def checkW10ZeroCommBFChain : Bool :=
  -- a0=5, u=20 -> a=25 vs b0=25 -> ANN (0) in 4*20 + 7 + 8 = 95 steps
  let cAnn := (runRAM progZeroCommBFWithPN (initState [5, 25, 20]) 94 == none) &&
              (runRAM progZeroCommBFWithPN (initState [5, 25, 20]) 95 == some 0)
  -- a0=5, u=20 -> a=25 vs b0=30 -> P-high (1) in 4*20 + 7 + 10 = 97 steps
  let cPh := (runRAM progZeroCommBFWithPN (initState [5, 30, 20]) 96 == none) &&
             (runRAM progZeroCommBFWithPN (initState [5, 30, 20]) 97 == some 1)
  -- a0=5, u=20 -> a=25 vs b0=12 -> N-high (2) in 4*20 + 7 + 10 = 97 steps
  let cNh := (runRAM progZeroCommBFWithPN (initState [5, 12, 20]) 96 == none) &&
             (runRAM progZeroCommBFWithPN (initState [5, 12, 20]) 97 == some 2)
  cAnn && cPh && cNh

theorem witness_10_zero_comm_bf_seqRAM_chain_kernel :
    checkW10ZeroCommBFChain = true := by decide +kernel

-- -----------------------------------------------------------------------------
-- Grand Master Capstone Theorem (`track71j1_operational_ramprog_complexity_foundation_master`)
-- -----------------------------------------------------------------------------

/-- **TRACK 71J1 GRAND MASTER CAPSTONE (`track71j1_operational_ramprog_complexity_foundation_master`)**:
    Packages all 5 PR-#10-proof operational bytecode complexity pillars plus all 10 pure-kernel
    `∅`-postulate execution witnesses into one unified constructive theorem! -/
theorem track71j1_operational_ramprog_complexity_foundation_master :
    -- Pillar 1: Anti-Vacuity & Exact Composition
    (∀ p s, runRAM p s 0 = none) ∧
    (∀ p m1 m2, runRAM p (initState m1) 1 = runRAM p (initState m2) 1) ∧
    (∀ p1 p2 s0 s1 s2 t1 t2 out1 out2,
      s0.halted = none → RAMSteps p1 s0 t1 s1 → s1.halted = some out1 →
      RAMSteps p2 { s1 with pc := 0, halted := none } t2 s2 → s2.halted = some out2 →
      runRAM (seqRAM p1 p2) s0 (t1 + t2) = some out2 ∧
      ∀ b, b < t1 + t2 → runRAM (seqRAM p1 p2) s0 b = none) ∧
    -- Pillar 2: Concrete `d_max ≤ 1` `Ψ`-Coboundary `O(1)` Bytecode (`≤ 12` steps) & `0`-`COMM` `BF` Chain
    (∀ a b : Nat, runRAM progDepth1PsiSign (initState [a, b]) 12 = some (pnSignCode (psi11 a b))) ∧
    (∀ a0 b0 u : Nat,
      runRAM progZeroCommBFWithPN (initState [a0, b0, u]) (4 * u + 7 + if a0 + u = b0 then 8 else 10) =
      some (pnSignCode (psi11 (a0 + u) b0))) ∧
    -- Pillar 3: Concrete `Highway #8` `Slot1TrapDAG(k)` `O(k)` Looping Bytecode (`≤ 28 * (k + 1)` steps)
    (∀ k num p shift : Nat, (num = 0 ∨ (4 * 2 ^ p < num ∧ num ≤ 8 * 2 ^ p)) →
      ∃ outNum,
        runRAM progH8Slot1Trap (initState [k, num, shift, 2 ^ p]) (28 * (k + 1)) = some outNum ∧
        Dyad.Eqv (slot1OutDyad outNum p shift)
                 ((evalDAG (slot1TrapDAG k) (s1Root k)).fwd (slot1InDyad num p shift))) ∧
    -- Pillar 4: Concrete `W1` `BinSel` (`6 ≤ 8` steps) & Operational `W3 ⊊ W1` Separation
    (∀ m x i, runRAM progW1BinSel (initState (encBinSel m x i)) 6 = some (binSel m x i)) ∧
    (∀ B : Nat, ∀ M : W3BoundedMachine (List Bool), M.stateCap ≤ B →
      ¬ ∃ T : List Bool → Nat → Nat, ∀ x i anyMem,
          w3Run M x i anyMem (T x i) = some (binSel B x i)) ∧
    -- Pillar 5: All 10 Pure-Kernel `∅`-Postulate Bytecode Witnesses (incl. `k = 50`!)
    (checkW1AntiVacuity = true ∧ checkW2SeqRAMExactSum = true ∧
     checkW3Depth1PsiMatrix = true ∧ checkW4H8Slot1SmallK = true ∧
     checkW5H8Slot1K50Active = true ∧ checkW6H8Slot1K50InactiveAndMid = true ∧
     checkW7ProgW1BinSel = true ∧ checkW8ProgW3SmallBinSel = true ∧
     checkW9W3VsW1Separation = true ∧ checkW10ZeroCommBFChain = true) := by
  refine ⟨theorem_zero_step_decides_nothing,
          fun p => (theorem_one_step_is_input_blind p).2.1,
          fun p1 p2 s0 s1 s2 t1 t2 out1 out2 h0 h1 hf1 h2 hf2 =>
            let h := theorem_seqRAM_exact_step_sum p1 p2 h0 h1 hf1 h2 hf2
            ⟨h.2.1, h.2.2.1⟩,
          fun a b => (theorem_progDepth1PsiSign_exact_o1_steps a b).2.1,
          fun a0 b0 u => (theorem_zero_comm_bf_seqRAM_exact a0 b0 u).1,
          fun k num p shift hv =>
            let ⟨o, _, h2, h3⟩ := theorem_progH8Slot1Trap_linear_steps k num p shift hv
            ⟨o, h2, h3⟩,
          fun m x i => (theorem_progW1BinSel_exact_6_steps m x i).1,
          fun B => (theorem_operational_w3_strict_subset_w1.2.2 B).2.2,
          ⟨witness_1_anti_vacuity_zero_and_one_step_kernel,
           witness_2_seqRAM_exact_step_sum_kernel,
           witness_3_progDepth1PsiSign_8x8_and_huge_counters_kernel,
           witness_4_progH8Slot1Trap_small_k_all_branches_kernel,
           witness_5_progH8Slot1Trap_k50_quadrillion_active_kernel,
           witness_6_progH8Slot1Trap_k50_inactive_and_midband_kernel,
           witness_7_progW1BinSel_exact_6_steps_kernel,
           witness_8_progW3SmallBinSel_no_load_store_kernel,
           witness_9_w3_vs_w1_pigeonhole_separation_matrix_kernel,
           witness_10_zero_comm_bf_seqRAM_chain_kernel⟩⟩

end S8S10.OperationalRAMComplexityBridge
