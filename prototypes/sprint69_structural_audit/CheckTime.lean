import NBvsBFPSPACEDichotomy

-- Checked against Flatency/s8s10-cdd101 at 2fc1dcad4c13f84fb0540b489da63493d8fe8c6a.
-- The time field is independent of the program in the upstream interface.
namespace S8S10.NBvsBFPSPACEDichotomy.Audit68B6

def zeroReportedTime : TQBFPolyDecider where
  decideQBF := evalQBF
  time := fun _ => 0
  polyC := 1
  polyDeg := 0
  polyC_pos := Nat.le_refl 1
  time_bound := fun _ => Nat.zero_le _
  correct := fun _ => rfl

theorem upstream_predicate_holds : TQBF_in_P := ⟨zeroReportedTime⟩

theorem upstream_negative_premise_is_impossible : ¬ (¬ TQBF_in_P) :=
  fun h => h upstream_predicate_holds

-- The NB predicate retains exactly the output obligation for some function.
-- This equivalence makes no assumption about the existence of such a function.
theorem nb_forgets_cost : NB_DetPolyRAM ↔
    ∃ f : ClosedTerm → Nat → Bool,
      ∀ T u w, NBHaltsWithTestWire T u w →
        f T u = Dyad.leb (w.fwd Dyad.one) Dyad.one := by
  constructor
  · rintro ⟨ev⟩
    exact ⟨ev.evalNB, ev.sound_nb⟩
  · rintro ⟨f, hf⟩
    exact ⟨{
      evalNB := f
      time := fun _ _ => 0
      polyC := 1
      polyDeg := 0
      polyC_pos := Nat.le_refl 1
      time_bound := fun _ _ => Nat.zero_le _
      sound_nb := hf
    }⟩

#print axioms nb_forgets_cost
#print axioms upstream_predicate_holds
#print axioms upstream_negative_premise_is_impossible

end S8S10.NBvsBFPSPACEDichotomy.Audit68B6
