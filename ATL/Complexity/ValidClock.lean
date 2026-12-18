import ATL.Complexity.ValidUnsat

/-! Charge the fixed signature test, insertion and elimination on the
word enlarged by one constructor. -/
namespace ATL.Complexity.ValidClock

def cost (r n : Nat) := 2*r+1 + (6*n+15 + 2^(364*(n+3+2)^2))

theorem bound (r n : Nat) : cost r n ≤ 2^((2*r+3300)*(n+2)^2) := by
  let k := 2*r+1+(6*n+15)
  let e := 364*(n+3+2)^2
  have one : n+2 ≤ (n+2)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have pad := Nat.mul_le_mul_left (2*r) (show 1 ≤ (n+2)^2 by omega)
  rw [Nat.mul_one] at pad
  have big := Nat.pow_le_pow_left (show n+3+2 ≤ 3*(n+2) by omega) 2
  rw [Nat.mul_pow] at big
  have le : k+e+1 ≤ (2*r+3300)*(n+2)^2 := by
    rw [Nat.add_mul]
    unfold k e
    omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  have h₁ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right k e)
  have h₂ := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left e k)
  have h₃ : k < 2^k := Nat.lt_two_pow_self
  rw [cost,← Nat.add_assoc,Nat.pow_succ 2 (k+e)]
  change k+2^e ≤ _
  omega

end ATL.Complexity.ValidClock
