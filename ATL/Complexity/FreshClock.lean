import ATL.Complexity.FreshPrepare

/-! The tape conversion has a quartic budget. The exponential solver
receives at most twice the source length plus one bit. -/
namespace ATL.Complexity.FreshClock
open FreshPrepare

def time (n : Nat) := budget n + 2^(364*(2*n+1+2)^2)

theorem setup (n : Nat) : budget n ≤ 3000*(n+2)^4 := by
  have high : (n+1)*FreshStep.step (2*n+6) ≤ 2900*(n+2)^4 := by
    have cap : FreshStep.step (2*n+6) ≤ 2900*(n+2)^3 := by
      have h := Nat.pow_le_pow_left (show 2*n+6+1+2 ≤ 5*(n+2) by omega) 3
      rw [Nat.mul_pow] at h
      have low : (n+2)^1 ≤ (n+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [Nat.pow_one] at low
      unfold FreshStep.step FreshBranch.cost AtomReader.cost
      omega
    rw [Nat.pow_succ (n+2) 3,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul cap (by omega)
  have low : (n+2)^1 ≤ (n+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at low
  unfold budget FreshPayload.cost
  omega

theorem bound (n : Nat) : time n ≤ 2^(1467*(n+2)^2) := by
  have square : n+2 ≤ (n+2)^2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have small : budget n ≤ 2^(1466*(n+2)^2) := by
    apply Nat.le_trans (setup n)
    have t := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := n+2))) 4
    have u := Nat.mul_le_mul (by decide : 3000 ≤ 2^12) t
    rw [← Nat.pow_mul,← Nat.pow_add] at u
    exact Nat.le_trans u (Nat.pow_le_pow_right (by decide) (by omega))
  have big := Nat.pow_le_pow_left (show 2*n+1+2 ≤ 2*(n+2) by omega) 2
  rw [Nat.mul_pow] at big
  have large : 2^(364*(2*n+1+2)^2) ≤ 2^(1466*(n+2)^2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_trans (Nat.add_le_add small large)
  rw [← Nat.mul_two,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ATL.Complexity.FreshClock
