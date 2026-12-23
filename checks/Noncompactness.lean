import ATL.Deduction.NoncompactnessSize
import ATL.Model.FiniteCheck

namespace ATL.Checks.Noncompactness
open ATL.Noncompactness

abbrev noneIn : DecidablePred ATL.Noncompactness.empty := fun _ => isFalse id

def ready : (n : Nat) → (delay n).CoalitionDecisions
  | 0 => ()
  | n+1 => (noneIn,ready n)

def trial (d : Nat) : Bool :=
  let check := (chain d).check (fun s _ => inferInstanceAs (Decidable (s.val = 0)))
  (List.finRange (d+1)).all fun s =>
    check goal (noneIn,((),()),()) s &&
    (List.range (d+2)).all fun n => check (delay n) (ready n) s == decide (n < s.val)

/-- info: true -/
#guard_msgs in
#eval (List.range 17).all trial

example : ∃ q, ∃ M : FiniteCGS 1 q 1, ∃ s, Holds M.toModel s (fun _ => False) :=
  noncompact.1 _ ⟨[],by simp⟩ (by simp)

example : FiniteSatisfiable (.conjunction 0 [delay 0,goal,delay 5,delay 0]) :=
  (finite_consistent _ (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro f (rfl | rfl | rfl | rfl)
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨5,rfl⟩
    · exact Or.inr ⟨0,rfl⟩)).1

end ATL.Checks.Noncompactness
