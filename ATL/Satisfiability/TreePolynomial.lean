import ATL.Satisfiability.TreeRowCost

/-! Explicit fixed-signature degree for the exponent of the eager probe
count. The power depends on the number of players. -/
namespace ATL.TreeAutomaton.Eval
open FinalTree AlternatingTree Model.Moore
variable {n p : Nat}

def scale (n : Nat) := (4 * (1 + 2 ^ n * 2) + 1) ^ n

theorem direction_bound (n m : Nat) : directions n m ≤ scale n * (m+2)^n := by
  unfold directions scale
  rw [← Nat.mul_pow]
  apply Nat.pow_le_pow_left
  unfold uniformMoves
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm 4 m]
  have := Nat.mul_le_mul_left (4 * (1 + 2 ^ n * 2)) (show m ≤ m+2 by omega)
  omega

theorem power_le (n m : Nat) :
    boundPower n m ≤ (17 + 5 * scale n) * (m+2)^(n+2) := by
  let w := m+2
  let z := w^(n+2)
  have mz : m+2 ≤ z := by
    change w ≤ w^(n+2)
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one w).symm)
      (Nat.pow_le_pow_right (by unfold w; omega) (by omega))
  have small : directions n m ≤ scale n * z :=
    Nat.le_trans (direction_bound n m)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have big : 2*m * (directions n m * (2*m)) ≤ 4 * (scale n * z) := by
    calc
      _ ≤ 2*w * ((scale n * w^n) * (2*w)) :=
        Nat.mul_le_mul (by unfold w; omega)
          (Nat.mul_le_mul (direction_bound n m) (by unfold w; omega))
      _ = 4 * (scale n * z) := by
        unfold z
        rw [Nat.pow_add,Nat.pow_two]
        change _ = (2*2) * _
        ac_rfl
  change _ ≤ (17 + 5 * scale n) * z
  rw [Nat.add_mul,Nat.mul_assoc]
  unfold boundPower Data.exponent
  omega

theorem fixed_player_probes (players : 0 < n) (f : InputFormula n p) :
    ((timed f).out = true ↔ ConcurrentSat players f.decode) ∧
    (timed f).probes ≤ 2 ^ ((17 + 5 * scale n) * (f.decode.nodeCount+2)^(n+2)) :=
  ⟨(timed_correct players f).1,Nat.le_trans (timed_bound f)
    (Nat.pow_le_pow_right (by decide) (power_le n _))⟩

end ATL.TreeAutomaton.Eval
