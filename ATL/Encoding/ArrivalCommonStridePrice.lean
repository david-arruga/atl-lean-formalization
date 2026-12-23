import ATL.Encoding.ArrivalCommonStrideRadices

/-! Address conversion has a fixed width throughout a successful call.
For products, a zero initial digit must not hide the cost of reading
the remaining nonzero radices. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup

theorem padded_cost (u n : Nat) (h : n < u) :
    Gauge.cost n (List.replicate (indexWidth u) false) = n*(2*indexWidth u+3) := by
  induction n with
  | zero => simp [Gauge.cost]
  | succ n ih =>
    rw [Writer.cost_snoc,ih (by omega),Gauge.padded u n (by omega),
      Tags.field_eq (⟨n,by omega⟩ : Fin u),putIndex_length,Nat.succ_mul n]
    rfl

theorem address_time (u n : Nat) (h : n < u) :
    Gauge.addressTime u n = n*(2*indexWidth u+4)+2 := by
  rw [Gauge.addressTime,padded_cost u n h,Nat.mul_add n,Nat.mul_add n]
  omega

theorem unit_bound {n r D : Nat} (a : n ≤ D) (b : r ≤ D) (c : r*n ≤ D) :
    Product.unitCost n r ≤ 7*D+4 := by
  rw [Product.unitCost,Nat.mul_add,Nat.mul_left_comm r 2]
  omega

theorem product_bound (rs : List Nat) (n D : Nat) (pos : 0 < rs.prod)
    (h : rs.prod ≤ D) (g : rs.prod*n ≤ D) :
    Product.cost rs n ≤ rs.length*(7*D+4)+1 := by
  induction rs generalizing n with
  | nil => simp [Product.cost]
  | cons r rs ih =>
    rw [List.prod_cons] at pos h g
    have hr := Nat.pos_of_mul_pos_right pos
    have hs := Nat.pos_of_mul_pos_left pos
    have ht := Nat.le_trans (Nat.le_mul_of_pos_left rs.prod hr) h
    have hj := Nat.le_trans (Nat.le_mul_of_pos_right r hs) h
    have hn := Nat.le_trans (Nat.le_mul_of_pos_left n pos) g
    rw [Nat.mul_comm r rs.prod,Nat.mul_assoc] at g
    have hk := Nat.le_trans (Nat.le_mul_of_pos_left (r*n) hs) g
    rw [Product.cost,List.length_cons,Nat.succ_mul]
    have := ih (r*n) hs ht g
    have := unit_bound hn hj hk
    omega

theorem digit_bound (rs : List Nat) (r D : Nat) (pos : 0 < rs.prod)
    (h : rs.prod ≤ D) (g : r*rs.prod ≤ D) :
    Product.cost (r::rs) 1 ≤ (rs.length+1)*(7*D+4)+1 := by
  have hr := Nat.le_trans (Nat.le_mul_of_pos_right r pos) g
  have u := unit_bound (show 1 ≤ D by omega) hr (show r*1 ≤ D by omega)
  rw [Nat.mul_comm] at g
  have t := product_bound rs r D pos h g
  rw [Product.cost,Nat.mul_one,Nat.succ_mul]
  omega

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
