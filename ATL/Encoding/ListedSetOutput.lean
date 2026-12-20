import ATL.Encoding.ListedSetSize

namespace ATL.Encoding.Listed.Sets
open Wire

theorem width_le (x : Source) : indexWidth x.states.val ≤ size x := by
  have := Nat.log2_le_self (x.states.val-1)
  have := x.states.property
  unfold size indexWidth
  omega

theorem polynomial (x : Source) (ok : x.Valid) :
    modelBits (normalize x) ≤ size x * (5+size x) :=
  Nat.le_trans (normalized_bounds x ok).2
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (width_le x) _))

theorem input_bound (x : Source) (ok : x.Valid) :
    (encode (normalize x)).length ≤
      size x * (5+indexWidth x.states.val) + labels x + query x := by
  rw [split_length]
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (normalized_bounds x ok).2 _) _

theorem table (x : Source) (ok : x.Valid) :
    x.states.val + (normalize x).target.game.transitionCount ≤
      x.states.val + x.states.val * 2^cardinalities x :=
  (normalize x).explicit_size ((validity x).mpr ok)

theorem table_bound (x : Source) (ok : x.Valid) :
    (normalize x).target.game.transitionCount ≤ x.states.val * 2^cardinalities x :=
  Nat.le_of_add_le_add_left (table x ok)

theorem output_bound (x : Source) (ok : x.Valid) :
    (encodeGame (normalize x).target).length ≤
      size x * (5+indexWidth x.states.val) + labels x + query x +
        x.states.val * 2^cardinalities x * indexWidth x.states.val := by
  have eq := length_balance (normalize x) ((validity x).mpr ok)
  have ew : (normalize x).states = x.states := rfl
  rw [ew] at eq
  have h := Nat.add_le_add (input_bound x ok)
    (Nat.mul_le_mul_right (indexWidth x.states.val) (table_bound x ok))
  apply Nat.le_trans _ h
  change _ ≤ (encode (normalize x)).length +
    (normalize x).target.game.transitionCount * indexWidth x.states.val
  omega

end ATL.Encoding.Listed.Sets
