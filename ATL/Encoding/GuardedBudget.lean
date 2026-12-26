import ATL.Encoding.GuardedWire

/-! Indexed input size counts dimensions, menu cardinalities in unary,
and all ordered tests. Names and actions are words. The emitted
intermediate includes every label bit and every transition entry. -/
namespace ATL.Encoding.Guarded.Input
open ToExplicit Listed.Forward

theorem widen {a i j : Nat} (h : a ≤ 2^i) (v : i ≤ j) : a ≤ 2^j :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) v)

theorem product {a b i j : Nat} (h : a ≤ 2^i) (v : b ≤ 2^j) :
    a*b ≤ 2^(i+j) := by rw [Nat.pow_add]; exact Nat.mul_le_mul h v

theorem combine {a b i : Nat} (h : a ≤ 2^i) (v : b ≤ 2^i) :
    a+b ≤ 2^(i+1) := by rw [Nat.pow_succ,Nat.mul_two]; exact Nat.add_le_add h v

theorem inc {a i : Nat} (h : a ≤ i) : a+1 ≤ 2^i :=
  Nat.le_trans (Nat.succ_le_succ h) Nat.lt_two_pow_self

variable (x : Input)

theorem count_bound (i : Fin x.states.val) :
    entries (x.rows i).menus ≤ 2^x.units := by
  have t := x.dimensions.2.2.2 i
  apply widen (Listed.entries_bound _)
  unfold mass at t
  omega

theorem transitions :
    (Bare.attach x.explicit).game.transitionCount ≤ 2^(2*x.units) := by
  rw [GameBounds.count_eq]
  have h := sum_constant (fun i => entries (x.rows i).menus) _ x.count_bound
  exact Nat.le_trans h (widen (product (Nat.le_refl _) (Nat.le_trans x.dimensions.2.2.1
    (Nat.le_of_lt Nat.lt_two_pow_self))) (by omega))

theorem row_bits (i : Fin x.states.val) :
    (wireRow (x.rows i)).out.length + 1 ≤ 2^(2*x.units+2) := by
  have a := x.dimensions.2.1
  have b := x.dimensions.2.2.2 i
  unfold mass at b
  have z : x.atoms.val + (Listed.choices (x.rows i).menus + x.players.val) ≤ 2*x.units :=
    by omega
  have t := product (x.count_bound i) (Nat.le_trans (width_le _) (inc x.dimensions.2.2.1))
  rw [row_length]
  exact combine (combine (Nat.le_trans z (Nat.le_of_lt Nat.lt_two_pow_self))
    (widen t (by omega))) Nat.one_le_two_pow

theorem pack_charge {s : Nat} (u : s+1 ≤ 2^(2*x.units+2)) :
    16*(x.states.val+1)*(s+1) ≤ 2^(3*x.units+6) :=
  widen (product (product (by decide : 16 ≤ 2^4) (inc x.dimensions.2.2.1)) u) (by omega)

theorem row_cost (i : Fin x.states.val) :
    (wireRow (x.rows i)).cost ≤ 2^(3*x.units+7) := by
  have u := x.dimensions.2.2.2 i
  exact combine (widen (exponential _) (by omega)) (x.pack_charge (x.row_bits i))

theorem prefix_cost :
    16 * (x.states.val+1) * (x.prefixBits.length+1) ≤ 2^(3*x.units+6) := by
  apply x.pack_charge
  have u := width_le x.states.val
  have a := x.players.property
  have b := x.atoms.property
  have c := x.states.property
  rw [prefix_length]
  apply inc
  unfold units
  omega

theorem write_cost : x.write.cost ≤ 2^(4*x.units+10) := by
  have s := x.dimensions.2.2.1
  have h := Nat.le_trans (sum_constant _ _ x.row_cost)
    (product (Nat.le_refl _) (Nat.le_trans s (Nat.le_of_lt Nat.lt_two_pow_self)))
  have v := Nat.le_trans (show 4*x.states.val ≤ 4*x.units by omega)
    (Nat.le_of_lt Nat.lt_two_pow_self)
  simp only [write,batch_cost]
  exact combine (combine (combine (widen h (by omega)) (widen v (by omega)))
    (widen (by decide : 2 ≤ 2^1) (by omega))) (widen x.prefix_cost (by omega))

end ATL.Encoding.Guarded.Input
