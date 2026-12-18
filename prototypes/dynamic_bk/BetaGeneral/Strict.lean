import ProofNoCaseATwoSubcases

/- The exact weight calculation uses the upstream evaluator. The closed-term
   replay producing this list of tokens is checked separately by matrix.py. -/
open S8S10.ProofNoCaseATwoSubcases
namespace BKStrict
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def witness : GALWord :=
  [.openB 0 1, .closeB 0 0, .closeB 0 0, .openB 0 0, .openB 0 0,
   .closeB 0 1, .openB 0 0, .openB 0 2, .closeB 0 1, .closeB 0 0,
   .closeB 0 0, .openB 0 0]

theorem ab0 : galToAb witness = abZero := by rfl

theorem threeQuarters :
    evalF (galToFWeight witness) origin = (⟨0,[true,false],rfl⟩ : CanonPoint) := by rfl

theorem strictDrop : CanonLt (evalF (galToFWeight witness) origin) origin :=
  Or.inr ⟨rfl, True.intro⟩

theorem fails : ¬ NonDropOrigin witness := by
  intro h
  exact (nonDropOrigin_iff_not_lt witness).mp h strictDrop

theorem excludes_if_replayed
    (R : ∀ (M : LTerm), ClosedTerm M → List BetaStepRecord → Prop)
    {M : LTerm} {hc : ClosedTerm M} {tr : List BetaStepRecord}
    (hr : R M hc tr) {r : BetaStepRecord} (hm : r ∈ tr)
    (h0 : r.abIn = galToAb witness)
    (hw : galToFWeight r.gAb = galToFWeight witness) :
    ¬ Open_NoStrictOriginDrop_Ab0Beta R := by
  intro h
  apply h M hc tr hr r hm (h0.trans ab0)
  rw [hw]
  exact strictDrop

#print axioms excludes_if_replayed
#print axioms ab0
#print axioms threeQuarters
#print axioms fails
end BKStrict
