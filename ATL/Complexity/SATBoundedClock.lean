import ATL.Complexity.SATBoundedPairs

/-! Charge all count probes, including unsuccessful ones, and the
structural check. The ceiling remains a finite-control parameter. -/
namespace ATL.Complexity.SATBoundedClock
open SATBoundedPairs

theorem poly (n : Nat) : 137000*(n+5)^10 ≤ 2^(10*n+48) := by
  have sm : n+5 ≤ 2^(n+3) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+3 = n+3+1 by omega,Nat.pow_succ]
      omega
  have p := Nat.mul_le_mul (by decide : 137000 ≤ 2^18) (Nat.pow_le_pow_left sm 10)
  rw [← Nat.pow_mul,← Nat.pow_add,show 18+(n+3)*10 = 10*n+48 by omega] at p
  exact p

theorem count (n k : Nat) : SATSlotCount.clock n k ≤ 2^(k+(10*n+48)) := by
  have h : SATSlotCount.clock n k ≤ (k+1)*(137000*(n+5)^10) := by
    have := SATCommonCheckClock.seek n
    have := SATRankGuard.bound n k
    have := SATRegisterClock.grow n 7 (by decide)
    have u := Nat.pow_le_pow_right (n := n+5) (by omega) (by decide : 7 ≤ 10)
    have v := Nat.mul_le_mul_left (k+1) u
    have w := Nat.le_mul_of_pos_left ((n+5)^7) (by omega : 0 < k+1)
    rw [Nat.mul_left_comm (k+1) 16801] at *
    rw [Nat.mul_left_comm (k+1) 137000]
    unfold SATSlotCount.clock; omega
  rw [Nat.pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul Nat.lt_two_pow_self (poly n))

theorem bound (k n : Nat) : clock k n ≤ 2^((5*k+50)*(n+2)^1) := by
  induction k with
  | zero =>
    simp only [clock,cost,Nat.add_zero,Nat.pow_one]
    exact Nat.le_trans (SATCommonCheckClock.bound n) (Nat.le_trans (poly n)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  | succ k ih =>
    let e := (5*(k+1)+50)*(n+2)^1
    have gap : (5*k+50)*(n+2)^1+2 ≤ e ∧ (3*(k+1)+47)*(n+2)^1+2 ≤ e ∧
        k+(10*n+48)+2 ≤ e := by
      unfold e
      simp only [Nat.pow_one,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    have lift (z t : Nat) (h : z ≤ 2^t) (l : t+2 ≤ e) : 4*z ≤ 2^e := by
      have u := Nat.pow_le_pow_right (n := 2) (by decide) l
      rw [Nat.pow_add,Nat.mul_comm] at u
      exact Nat.le_trans (Nat.mul_le_mul_left _ h) u
    have := lift _ _ ih gap.1
    have := lift _ _ (SATCommonClock.clock (k+1) n) gap.2.1
    have := lift _ _ (count n k) gap.2.2
    change clock (k+1) n ≤ 2^e
    unfold clock at *
    rw [cost]
    omega

end ATL.Complexity.SATBoundedClock
