import ATL.Encoding.ArrivalGateCopy

/-! An answer is permanent. A last live predecessor is enough to
certify the first halt of the composite system. -/
namespace ATL.Encoding.Listed.Forward.Gate
open Complexity
variable {n a : Nat} (M : Machine n a)

def First (w : Word) (t : Nat) (b : Bool) :=
  answer (run M t (start M w)) = some b ∧
  ∀ i, i < t → answer (run M i (start M w)) = none

theorem fixed {s : System n a} {b : Bool} (h : answer s = some b) (t : Nat) :
    run M t s = s := by
  have g : tick M s = s := by
    cases s with
    | mk phase front back =>
      cases phase <;> simp only [answer] at h
      all_goals try contradiction
      · cases back with
        | mk p f d =>
          cases p with
          | fetch q =>
            simp [Engine.halted] at h
            simp [tick,Engine.pulse,h.1]
          | commit => contradiction
      · rfl
  induction t with
  | zero => rfl
  | succ t ih => rw [run,g,ih]

theorem first {w : Word} {t : Nat} {b : Bool}
    (live : answer (run M t (start M w)) = none)
    (last : answer (run M (t+1) (start M w)) = some b) :
    First M w (t+1) b := by
  refine ⟨last,fun i lt => ?_⟩
  cases h : answer (run M i (start M w)) with
  | none => rfl
  | some c =>
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
    rw [e,add,fixed M h] at live
    rw [live] at h
    contradiction

theorem rejected {w : Word} {t : Nat} (h : M.FirstHalt w t false) :
    First M w (t+1) false := by
  apply first
  · rw [advance M h _ (Nat.le_refl _)]
    rfl
  · rw [reject M h]
    rfl

end ATL.Encoding.Listed.Forward.Gate
