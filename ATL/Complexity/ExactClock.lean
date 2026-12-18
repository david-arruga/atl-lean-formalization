import ATL.Complexity.ExactPrepare

/-! Quadratic compression after indexing. The solver receives a word
no longer than the original. -/
namespace ATL.Complexity.ExactClock
open ExactPrepare

def time (n : Nat) := cost n + 2^(364*(n+2)^2)

theorem compression (n : Nat) : ExactRun.cost n ≤ 4*(n+2)^2 := by
  simp only [ExactRun.cost,Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_left_comm n 2]
  omega

theorem setup (n : Nat) : cost n ≤ 93*(n+5)^5 := by
  have sq := Nat.pow_le_pow_left (show n+2 ≤ n+5 by omega) 2
  have le := Nat.pow_le_pow_right (n := n+5) (by omega) (show 2 ≤ 5 by decide)
  have := compression n
  unfold cost SATPrepare.budget
  omega

theorem bound (n : Nat) : time n ≤ 2^(365*(n+2)^2) := by
  have square : n+2 ≤ (n+2)^2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have small : cost n ≤ 2^(364*(n+2)^2) := by
    apply Nat.le_trans (setup n)
    have t := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := n+5))) 5
    have u := Nat.mul_le_mul (by decide : 93 ≤ 2^7) t
    rw [← Nat.pow_mul,← Nat.pow_add] at u
    exact Nat.le_trans u (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_trans (Nat.add_le_add_right small _)
  rw [← Nat.mul_two,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ATL.Complexity.ExactClock
