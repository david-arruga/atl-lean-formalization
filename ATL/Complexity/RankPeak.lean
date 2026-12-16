import ATL.Complexity.RankStream

/-! No partial rank or its multiplication intermediate exceeds the
row index range. Range endpoints and counts may equal the volume. -/
namespace ATL.Complexity.RankPeak
open ActiveMenus RankStream

theorem childBound (x : Entry) (b : Nat) (i : Fin x.radix) (u : Bool) :
    b*x.radix ≤ b*x.radix+i.val ∧ child u x.radix b i < (b+1)*x.radix ∧
    b*x.radix+i.val < (b+1)*x.radix := by
  have h := Nat.le_mul_of_pos_right b (Nat.lt_of_lt_of_le (by decide : 0 < 2) x.active)
  rw [Nat.succ_mul]
  unfold child
  have := x.active
  split <;> omega

theorem peak (mask : Nat → Bool) (xs : List Entry) (b : Nat) (z : Result) (M : Nat)
    (bound : (b+1)*volume xs ≤ M) (h : z.peak < M) :
    (emit mask xs b z).peak < M := by
  have l := Nat.le_trans (Nat.le_mul_of_pos_right (b+1) (positive xs)) bound
  induction xs generalizing b z with
  | nil => rw [emit]; exact (Nat.max_lt.mpr ⟨l,h⟩)
  | cons x xs ih =>
    rw [emit]
    refine Nat.max_lt.mpr ⟨l,?_⟩
    change (b+1)*(x.radix*volume xs) ≤ M at bound
    rw [← Nat.mul_assoc] at bound
    generalize List.finRange x.radix = ds
    induction ds with
    | nil => exact h
    | cons i ds tail =>
      have e := (childBound x b i (mask x.player)).2.1
      have f := Nat.le_trans (Nat.mul_le_mul_right (volume xs) e) bound
      exact ih _ _ f tail (Nat.le_trans (Nat.le_mul_of_pos_right _ (positive xs)) f)

end ATL.Complexity.RankPeak
