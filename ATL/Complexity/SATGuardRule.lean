import ATL.Complexity.SATGuardLoop

/-! Characterize both vote guards by scans in agent order. The
designated outsider is the first nonmember in that order. -/
namespace ATL.Complexity.SATGuardRule
open SATVoteGuard SATGuardLoop TypeElimination.Voting

variable {n : Nat} (c : Vector Bool n) (v : Votes n) (j : Nat)
def inside (a : Fin n) := c[a.val]
def pos (a : Fin n) := !inside c a || decide (v a = .inl j)
def agrees (a : Fin n) := inside c a == (v a).isLeft
def neg (a : Fin n) := inside c a || decide (v a = .inr j)
def all (f : Fin n → Bool) := check f (fun _ => true) (List.finRange n)

theorem every (f : Fin n → Bool) : all f = true ↔ ∀ a, f a = true := by
  have eq (xs : List (Fin n)) : check f (fun _ => true) xs = xs.all f := by
    induction xs <;> simp_all [check]
  simp [all,eq,List.all_eq_true]

theorem positive_iff : all (pos c v j) = true ↔ positive c v j := by
  rw [every]
  unfold positive
  apply forall_congr'
  intro a
  cases h : c[a.val] <;> simp [pos,inside,h]

theorem first (xs : List (Fin n)) :
    check (neg c v j) (inside c) xs =
      ((xs.find? (fun a => !c[a.val])).map fun a => decide (v a = .inr j)).getD true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : c[a.val] <;> simp [check,neg,inside,h,ih]

theorem same : all (agrees c v) = true ↔ Vector.ofFn (fun a => (v a).isLeft) = c := by
  rw [every]
  constructor
  · intro h
    apply Vector.ext
    intro i hi
    have e := (beq_iff_eq.mp (h ⟨i,hi⟩)).symm
    simpa [inside] using e
  · intro h a
    simp [agrees,inside,← h]

theorem negative_iff :
    (all (inside c) || (all (agrees c v) && check (neg c v j) (inside c) (List.finRange n))) =
      true ↔ negative c v j := by
  rw [Bool.or_eq_true,Bool.and_eq_true,every,same,first,negative]
  unfold inside
  change (_ ∨ _ ∧ ((outsider c).map _).getD true = true) ↔ _
  cases e : outsider c with
  | some a => simp
  | none =>
    have h (a : Fin n) : c[a.val] = true := by
      simpa using List.find?_eq_none.mp e a (by simp)
    simp [h]

end ATL.Complexity.SATGuardRule
