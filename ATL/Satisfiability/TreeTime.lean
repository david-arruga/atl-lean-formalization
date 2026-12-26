import ATL.Satisfiability.TreeGrowth

/-! Single-exponential nonemptiness with setup, reads and all sweeps
in the indexed word model. The number of players is fixed in the
complexity assertion. This is a separate route from model search. -/
namespace ATL.TreeAutomaton.Eval.Run
open AlternatingTree Work Model.Moore

def width (n m : Nat) := boundPower n m + n + 4

theorem limits (n m p : Nat) (a : p ≤ m) :
    Limits (2 ^ width n m) n m p (2*m) (directions n m) := by
  have large : 15 ≤ 2 ^ width n m :=
    Nat.le_trans (by decide : 15 ≤ 2^4) (Nat.pow_le_pow_right (by decide)
      (by unfold width; omega))
  have base : 2 ≤ 2 ^ width n m := Nat.le_trans (by decide) large
  have bound {x : Nat} (h : x ≤ width n m) : Under (2^width n m) x 1 :=
    Under.unit base (Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self))
  have cells := fits.cap (2*m)
  constructor
  · exact large
  all_goals first
    | apply bound; unfold width boundPower Data.exponent; omega
    | apply Under.unit base
      first
      | apply Nat.pow_le_pow_right (by decide)
      | apply Nat.le_trans cells; apply Nat.pow_le_pow_right (by decide)
      unfold width boundPower Data.exponent
      omega

theorem total_le (n m p : Nat) (a : p ≤ m) :
    total n m p ≤ 2 ^ (width n m * 53) := by
  have u := limits n m p a
  have s := u.small
  have z := s 1 (by decide)
  have t := s 3 (by decide)
  have projection := (u.nodes.mul ((t.mul u.nodes).add (s 11 (by decide)))).add (s 2 (by decide))
  have menu := (t.mul u.players).add (s 6 (by decide))
  have solve := u.setup.add ((u.sweeps rfl).add z)
  have all := projection.add (menu.add (solve.add z))
  rw [Nat.pow_mul]
  exact (all.raise (by decide : _ ≤ 53)).le

def coefficient (n : Nat) := (17 + 5 * scale n + (n+4)) * 53

theorem exponent_le (n m : Nat) :
    width n m * 53 ≤ coefficient n * (m+2)^(n+2) := by
  unfold coefficient
  rw [Nat.mul_right_comm, Nat.add_mul]
  apply Nat.mul_le_mul_right
  unfold width
  rw [Nat.add_assoc]
  exact Nat.add_le_add (power_le n m)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem indexed_time {n p : Nat} (players : 0 < n) (f : InputFormula n p) :
    ((clock f).out = true ↔ ConcurrentSat players f.decode) ∧
    (clock f).probes ≤ 2 ^ (coefficient n * (f.decode.nodeCount+2)^(n+2)) :=
  ⟨clock_correct players f,Nat.le_trans (clock_spec f).2
    (Nat.le_trans (total_le _ _ _ (ids_bound f))
      (Nat.pow_le_pow_right (by decide) (exponent_le n _)))⟩

/-- The nonemptiness target is the original machine, before projection.
The state and alphabet enumeration takes place on the projected input. -/
theorem nonempty_time {n p : Nat} (players : 0 < n) (f : InputFormula n p) :
    ((clock f).out = true ↔
      ∃ V, (machine (FinalTree.uniformMoves n f.decode.nodeCount) false f.decode).Accepts V) ∧
    (clock f).probes ≤ 2 ^ (coefficient n * (f.decode.nodeCount+2)^(n+2)) :=
  ⟨(indexed_time players f).1.trans (satisfiable players f.decode),(indexed_time players f).2⟩

end ATL.TreeAutomaton.Eval.Run
