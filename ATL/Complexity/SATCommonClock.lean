import ATL.Complexity.SATCommonNext

/-! Single-exponential transition bound for the fixed-size pair
controller. The control size itself depends on the slot count. -/
namespace ATL.Complexity.SATCommonClock
open SATCommonNext SATCommonGuard

theorem visitor (m b : Nat) :
    SATSlotMatch.budget b (SATRankGuard.budget b m)+1 ≤ 2^(8*b+m+42) := by
  have sm : b+5 ≤ 2^(b+3) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show b+1+3 = b+3+1 by omega,Nat.pow_succ]
      omega
  have p := Nat.pow_le_pow_left sm 7
  rw [← Nat.pow_mul] at p
  have q : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have r := Nat.mul_le_mul q (Nat.mul_le_mul_left 16801 p)
  rw [Nat.mul_left_comm (2^m) 16801,← Nat.pow_add] at r
  have g := Nat.le_trans (SATRankGuard.bound b m) r
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (show b ≤ 2^(b+3) by omega)) g
  rw [Nat.mul_assoc 4 (2^(b+3)),Nat.mul_left_comm (2^(b+3)) 16801,← Nat.pow_add] at t
  let e := b+3+(m+(b+3)*7)
  have v := Nat.le_trans p (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by unfold e; omega : (b+3)*7 ≤ e))
  have a := SATSlotMatch.bound b (SATRankGuard.budget b m)
  have := Nat.two_pow_pos e
  rw [show 8*b+m+42 = 18+e by unfold e; omega,Nat.pow_add]
  change 4*b*SATRankGuard.budget b m ≤ 4*(16801*2^e) at t
  omega

theorem scan (m b : Nat) : budget b m ≤ 2^(16*b+m+47) := by
  have a := SATChildClock.single b _ (SATSlotMatch.budget b (SATRankGuard.budget b m))
    (Nat.le_refl (2^(4*b)))
  rw [show 16*b+m+47 = 8*b+5+(8*b+m+42) by omega,Nat.pow_add]
  exact Nat.le_trans a (Nat.mul_le_mul_left _ (visitor m b))

theorem clock (m b : Nat) : cost m b ≤ 2^((3*m+47)*(b+2)^1) := by
  have q : m ≤ 2^m := Nat.le_of_lt Nat.lt_two_pow_self
  have r := Nat.mul_le_mul q (Nat.mul_le_mul q (scan m b))
  rw [← Nat.pow_add,← Nat.pow_add] at r
  refine Nat.le_trans r (Nat.pow_le_pow_right (by decide) ?_)
  rw [Nat.pow_one,Nat.mul_add,Nat.add_mul]
  omega

end ATL.Complexity.SATCommonClock
