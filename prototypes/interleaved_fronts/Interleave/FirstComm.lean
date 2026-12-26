import DRAcyclicAndBoxPairingZeroComm

/-!
The exact logical interface to Track 56A. Only the first possible same-origin
COMM matters. The geometric argument for the prefix property is in FirstComm.md.
This file checks the reduction in both directions, not the projection argument.
-/

namespace Track56A.FirstComm

abbrev Schedule := List (Nat × Nat)
variable {X : PosHomeo} {br : Nat → PosHomeo → PosHomeo}

/-- Quantifies over true COMM-free prefixes only. No premise on later steps. -/
def PrefixSafe (br : Nat → PosHomeo → PosHomeo) (net : OpNet) : Prop :=
  ∀ (s : Schedule), IsZeroCommTrace (runOpSched br net s).2 →
    ∀ i j, StepNoSameOriginComm (runOpSched br net s).1 i j

def Detects (br : Nat → PosHomeo → PosHomeo) (net : OpNet) : Prop :=
  ∀ (s : Schedule), IsZeroCommTrace (runNoWeightSched (eraseWeights net) s).2 →
    IsZeroCommTrace (runOpSched br net s).2

private theorem nw_snoc (i j : Nat) (net : NoWeightNet) (s : Schedule) :
    IsZeroCommTrace (runNoWeightSched net (s ++ [(i,j)])).2 ↔
    IsZeroCommTrace (runNoWeightSched net s).2 ∧
      (stepNoWeightOpNet (runNoWeightSched net s).1 i j).2 ≠ some .comm := by
  induction s generalizing net with
  | nil => simp [IsZeroCommTrace, runNoWeightSched]
  | cons e s ih =>
    rcases e with ⟨a,b⟩
    simp only [IsZeroCommTrace, List.cons_append, runNoWeightSched,
      List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [ih, and_assoc]

private theorem along_snoc (i j : Nat) (net : OpNet) (s : Schedule) :
    NoSameOriginCommAlong br net (s ++ [(i,j)]) ↔
    NoSameOriginCommAlong br net s ∧ StepNoSameOriginComm (runOpSched br net s).1 i j := by
  induction s generalizing net with
  | nil => simp [NoSameOriginCommAlong, runOpSched]
  | cons e s ih =>
    rcases e with ⟨a,b⟩
    simp only [List.cons_append, NoSameOriginCommAlong, runOpSched]
    rw [ih, and_assoc]

private theorem same_origin_nw_ann (net : OpNet) (i j : Nat)
    (u v : OpNode) (em : OpWire)
    (hu : findOpNode net.nodes i = some u) (hv : findOpNode net.nodes j = some v)
    (he : net.wires.find? (fun e => e.src == .node i .p0 && e.dst == .node j .p0) = some em)
    (htu : u.tag = .posTag .dupPos) (htv : v.tag = .negTag .dupNeg)
    (ho : u.origin = v.origin) :
    (stepNoWeightOpNet (eraseWeights net) i j).2 = some .ann := by
  have find_map {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
      (l.map f).find? p = (l.find? (fun z => p (f z))).map f := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.find?_cons]
      split <;> simp [ih]
  unfold stepNoWeightOpNet stepNoWeightStage1 eraseWeights findNWNode
  dsimp only
  rw [find_map, find_map, find_map]
  unfold findOpNode at hu hv
  dsimp only [eraseNodeWeight, eraseWireWeight]
  rw [hu, hv, he]
  simp [htu, htv, ho, eraseNodeWeight]

private theorem snoc_induction {P : Schedule → Prop} (s : Schedule)
    (nil : P []) (snoc : ∀ t e, P t → P (t ++ [e])) : P s := by
  suffices aux : ∀ a b : Schedule, P a → P (a ++ b) by
    simpa using aux [] s nil
  intro a b
  induction b generalizing a with
  | nil => simp
  | cons e t ih =>
    intro h
    simpa using ih (a ++ [e]) (snoc a e h)

/-- The forward result used here is Track 56A's unconditional simulation. -/
theorem prefix_iff_detects (hX : HighRayShift X) (hb : ∀ k w, HighRayBridge w (br k w))
    (ct : ClosedTerm) : PrefixSafe br (translateOpNet X ct) ↔ Detects br (translateOpNet X ct) := by
  let net := translateOpNet X ct
  have iff56 := theorem_zeroComm_noweight_converse_iff_noFirstSameOriginComm hX hb ct
  have forward := theorem_unconditional_all_closed_utlc_all_u_zero_comm_detLinearRAM hX hb ct
  constructor
  · intro safe s
    induction s using snoc_induction with
    | nil => intro _; simp [IsZeroCommTrace, runOpSched]
    | snoc s e ih =>
      rcases e with ⟨i,j⟩
      intro nw
      have nw0 := ((nw_snoc i j (eraseWeights net) s).mp nw).1
      have real := ih nw0
      have along := (iff56 s nw0).mp ⟨real, (forward s real).1⟩
      exact ((iff56 _ nw).mpr ((along_snoc i j net s).mpr ⟨along, safe s real i j⟩)).1
  · intro detects s real i j u v em hu hv he htu htv ho
    obtain ⟨top, labels, _⟩ := forward s real
    have nw0 : IsZeroCommTrace (runNoWeightSched (eraseWeights net) s).2 := labels ▸ real
    have nw : IsZeroCommTrace (runNoWeightSched (eraseWeights net) (s ++ [(i,j)])).2 := by
      apply (nw_snoc i j _ s).mpr
      refine ⟨nw0, ?_⟩
      change eraseWeights (runOpSched br net s).1 = _ at top
      rw [← top, same_origin_nw_ann _ i j u v em hu hv he htu htv ho]
      decide
    have real1 := detects _ nw
    have along := (iff56 _ nw).mp ⟨real1, (forward _ real1).1⟩
    exact ((along_snoc i j net s).mp along).2 u v em hu hv he htu htv ho

theorem zero_prefix_bisim (hX : HighRayShift X) (hb : ∀ k w, HighRayBridge w (br k w))
    (ct : ClosedTerm) (safe : PrefixSafe br (translateOpNet X ct)) (s : Schedule)
    (nw : IsZeroCommTrace (runNoWeightSched (eraseWeights (translateOpNet X ct)) s).2) :
    let net := translateOpNet X ct
    IsZeroCommTrace (runOpSched br net s).2 ∧
    eraseWeights (runOpSched br net s).1 = (runNoWeightSched (eraseWeights net) s).1 ∧
    (runOpSched br net s).2 = (runNoWeightSched (eraseWeights net) s).2 ∧
    noWeightTotalRamOps ct s = ct.term.size + 17 * s.length := by
  have real := (prefix_iff_detects hX hb ct).mp safe s nw
  exact ⟨real, theorem_unconditional_all_closed_utlc_all_u_zero_comm_detLinearRAM hX hb ct s real⟩

end Track56A.FirstComm
