import ATL.Encoding.RelationGrowth

namespace ATL.Encoding.Listed.Relation
open RelationCheck
variable {k p : Block.Positive} {q r : Nat}


theorem scale_witness (C d N : Nat) :
    ∃ n : Nat, N < n ∧ C*(46*n+37)^d < 2^n := by
  let m := N+C+3*d+8
  let n := 2^(m+m)
  have a : m*m < n := by
    unfold n
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  have high : N < n := by
    have := Nat.le_mul_of_pos_right m (show 0 < m by unfold m; omega)
    unfold m at *
    omega
  have u : 46*n+37 ≤ 2^(7+(m+m)) := by
    rw [Nat.pow_add]
    change 46*n+37 ≤ 128*n
    omega
  have e : C+(7+(m+m))*d < n := by
    have t : 7+(m+m) ≤ m*3 := by unfold m; omega
    have f : 1+3*d ≤ m := by unfold m; omega
    have c : C ≤ m := by unfold m; omega
    apply Nat.lt_of_le_of_lt _ a
    apply Nat.le_trans _ (Nat.mul_le_mul_left m f)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc]
    exact Nat.add_le_add c (Nat.mul_le_mul_right d t)
  refine ⟨n,high,?_⟩
  apply Nat.lt_of_le_of_lt _ (Nat.pow_lt_pow_right (by decide : 1 < 2) e)
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left u _)

/-- The counter grows faster than every polynomial on reduced valid
self-comparisons with arbitrary masks when the player count varies. -/
theorem no_uniform_polynomial (C d N : Nat) (back : Bool) :
    ∃ n, ∀ m : Vector Bool (n+1),
      let z := stress n m
      let w := pair.bits z
      N < w.length ∧ legal z ∧ Sets.Reduced (source (lhs z)) ∧ Sets.Reduced (source (rhs z)) ∧
        (meter w back).1 = some true ∧ C*w.length^d < (meter w back).2 := by
  obtain ⟨n,h,g⟩ := scale_witness C d N
  refine ⟨n,?_⟩
  intro m z w
  have len : w.length = 46*n+37 := growth_size n m
  refine ⟨by omega,⟨Wire.Growth.valid n,Wire.Growth.valid n⟩,clean_growth n,clean_growth n,
    (erase_meter _ _).trans (growth_yes n m back),?_⟩
  have l : probes (lhs z) (rhs z) (selected z) back ≤ (meter w back).2 := by
    unfold meter
    have read : (pair.run w).1 = some (z,[]) := (pair.exactRead ..).mpr (by simp [w])
    simp only [read,run,data_eq,probes]
    omega
  rw [len]
  apply Nat.lt_of_lt_of_le g
  apply Nat.le_trans _ l
  rw [growth_reads]
  have step : 2^n ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans step
  apply Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=n+1)))
  exact Nat.le_mul_of_pos_left _ (by cases back <;> decide)

end ATL.Encoding.Listed.Relation
