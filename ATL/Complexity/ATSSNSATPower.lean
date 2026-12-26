import ATL.Complexity.ATSSNSATReduction

/-! MC-011. A single power bounds the indexed SNSAT writer when the
three input dimensions have a common bound. The charge includes the
listed rows, addresses, headers, masks and temporal formula. No level
answer is needed to evaluate this bound or to generate the word. -/
namespace ATL.Complexity.ATSSNSAT.Power
open Emit
variable {k d q w B : Nat}

theorem product {x y a b i j : Nat}
    (l : x ≤ a*(B+1)^i) (r : y ≤ b*(B+1)^j) :
    x*y ≤ (a*b)*(B+1)^(i+j) := by
  apply Nat.le_trans (Nat.mul_le_mul l r)
  rw [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem states_bound (n p B : Nat) (hn : n ≤ B) (hp : p ≤ B) :
    (8*n+3)*p ≤ 8*(B+1)^2 := by
  have v := Nat.mul_le_mul (show 8*n+3 ≤ 8*(B+1) by omega)
    (show p ≤ B+1 by omega)
  rw [Nat.pow_two,← Nat.mul_assoc]
  exact v

theorem proposals (hq : q ≤ 8*(B+1)^2) (hw : w ≤ 9*(B+1)^2) :
    proposalCost q w ≤ 2176*(B+1)^4 := by
  have a : 1 ≤ (B+1)^2 := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ (B+1)^4 := Nat.one_le_pow _ _ (by omega)
  have h := product hq (show 12*w+160 ≤ 268*(B+1)^2 by omega)
  change _ ≤ 2144*(B+1)^4 at h
  unfold proposalCost
  omega

theorem menus (hd : d ≤ 2*(B+1)) (hq : q ≤ 8*(B+1)^2) (hw : w ≤ 9*(B+1)^2) :
    menuCost d q w ≤ 8824*(B+1)^5 := by
  have a : 1 ≤ (B+1)^4 := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ (B+1)^5 := Nat.one_le_pow _ _ (by omega)
  have c := proposals hq hw
  have h := product (show d ≤ 2*(B+1)^1 by simpa using hd)
    (show 2*proposalCost q w + 48 ≤ 4400*(B+1)^4 by omega)
  change _ ≤ 8800*(B+1)^5 at h
  unfold menuCost
  omega

theorem rows (hk : k ≤ 2*(B+1)) (hd : d ≤ 2*(B+1))
    (hq : q ≤ 8*(B+1)^2) (hw : w ≤ 9*(B+1)^2) :
    rowCost k d q w ≤ 35520*(B+1)^6 := by
  have a : 1 ≤ (B+1)^5 := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ (B+1)^6 := Nat.one_le_pow _ _ (by omega)
  have c := menus hd hq hw
  have h := product (show k ≤ 2*(B+1)^1 by simpa using hk)
    (show 2*menuCost d q w + 40 ≤ 17688*(B+1)^5 by omega)
  change _ ≤ 35376*(B+1)^6 at h
  unfold rowCost
  omega

theorem table (hk : k ≤ 2*(B+1)) (hd : d ≤ 2*(B+1))
    (hq : q ≤ 8*(B+1)^2) (hw : w ≤ 9*(B+1)^2) :
    tableCost k d q w ≤ 568912*(B+1)^8 := by
  have a : 1 ≤ (B+1)^6 := Nat.one_le_pow _ _ (by omega)
  have b : 1 ≤ (B+1)^8 := Nat.one_le_pow _ _ (by omega)
  have c := rows hk hd hq hw
  have h := product hq (show 2*rowCost k d q w + 72 ≤ 71112*(B+1)^6 by omega)
  change _ ≤ 568896*(B+1)^8 at h
  unfold tableCost
  omega

theorem bound_eighth (m n p B : Nat) (hm : m ≤ B) (hn : n ≤ B) (hp : p ≤ B) :
    bound m n p ≤ 2000000*(B+1)^8 := by
  have q' := states_bound n p B hn hp
  have a : B+1 ≤ (B+1)^2 := Nat.le_self_pow (by decide) _
  have b : (B+1)^2 ≤ (B+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h : budget m n p ≤ 568912*(B+1)^8 :=
    table (by omega) (by omega) q' (by omega)
  have f := Nat.mul_le_mul (show p ≤ B+1 by omega)
    (show 42+3*(m+p+1) ≤ 48*(B+1) by omega)
  rw [Nat.mul_left_comm _ 48,← Nat.pow_two] at f
  unfold bound
  omega

theorem scale (c L d i : Nat) :
    (c*(L+1)^d + 1)^i ≤ (c+1)^i * (L+1)^(d*i) := by
  have one : 1 ≤ (L+1)^d := Nat.one_le_pow _ _ (by omega)
  have h : c*(L+1)^d + 1 ≤ (c+1)*(L+1)^d := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have u := Nat.pow_le_pow_left h i
  rw [Nat.mul_pow,← Nat.pow_mul] at u
  exact u

variable {m n p : Nat} (x : Instance m n p) (h : 0 < p)

theorem eighth (B : Nat) (hm : m ≤ B) (hn : n ≤ B) (hp : p ≤ B) :
    (write x h).cost ≤ 2000000*(B+1)^8 :=
  Nat.le_trans (compiled x h).2.2.2 (bound_eighth m n p B hm hn hp)

theorem scaled (c L d : Nat) (hm : m ≤ c*(L+1)^d) (hn : n ≤ c*(L+1)^d)
    (hp : p ≤ c*(L+1)^d) :
    (write x h).cost ≤ 2000000*(c+1)^8*(L+1)^(d*8) := by
  apply Nat.le_trans (eighth x h _ hm hn hp)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (scale c L d 8)

end ATL.Complexity.ATSSNSAT.Power
