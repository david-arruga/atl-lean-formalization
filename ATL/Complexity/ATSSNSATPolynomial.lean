import ATL.Complexity.ATSSNSATDegree

/-! A monomial bound on the sequential reduction. The tighter
estimate in Input.fine grows as L^4 times the destination width.
This file deliberately rounds the width up to a linear term. -/
namespace ATL.Complexity.ATSSNSAT.Input
open Encoding

private theorem next (L a b d : Nat) {x : Nat} (h : x ≤ a*(L+1)^d) :
    L*(2*x+b) ≤ (2*a+b)*(L+1)^(d+1) := by
  have v : 1 ≤ (L+1)^d := Nat.one_le_pow _ _ (by omega)
  rw [Nat.pow_succ',Nat.mul_left_comm (2*a+b)]
  apply Nat.mul_le_mul (Nat.le_succ L)
  rw [Nat.add_mul,Nat.mul_assoc]
  have := Nat.mul_le_mul_left b v
  omega

private theorem stepBound (L a b c d : Nat) {x : Nat} (h : x ≤ a*(L+1)^d) :
    L*(2*x+b)+c ≤ (2*a+b+c)*(L+1)^(d+1) := by
  rw [Nat.add_mul (2*a+b)]
  exact Nat.add_le_add (next L a b d h) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem proposal (L : Nat) :
    Emit.proposalCost (3*L) (indexWidth (3*L)) ≤ 620*(L+1)^2 := by
  have h : 12*indexWidth (3*L)+160 ≤ 196*(L+1) := by
    have := Nat.log2_le_self (3*L-1)
    unfold indexWidth
    omega
  have j := Nat.mul_le_mul (show 3*L ≤ 3*(L+1) by omega) h
  have t : 3*(L+1)*(196*(L+1)) = 588*(L+1)^2 := by
    rw [Nat.pow_two,Nat.mul_mul_mul_comm]
  rw [t] at j
  have : 1 ≤ (L+1)^2 := Nat.one_le_pow _ _ (by omega)
  unfold Emit.proposalCost
  omega

theorem table (L : Nat) :
    Emit.tableCost L L (3*L) (indexWidth (3*L)) ≤ 17080*(L+1)^5 := by
  have a : Emit.menuCost L (3*L) (indexWidth (3*L)) ≤ 1312*(L+1)^3 :=
    stepBound L 620 48 24 2 (proposal L)
  have b : Emit.rowCost L L (3*L) (indexWidth (3*L)) ≤ 2808*(L+1)^4 :=
    stepBound L 1312 40 144 3 a
  have c := next L 2808 72 4 b
  change L*(2*Emit.rowCost L L (3*L) (indexWidth (3*L))+72) ≤ 5688*(L+1)^5 at c
  have : 1 ≤ (L+1)^5 := Nat.one_le_pow _ _ (by omega)
  unfold Emit.tableCost
  rw [Nat.mul_assoc 3 L]
  omega

theorem polynomial (w : Word) :
    (translate w).cost ≤ (36000+fallback.cost)*(w.length+1)^5 := by
  apply Nat.le_trans (fine w)
  let L := w.length
  have a := table L
  have b : L*(42+3*L) ≤ 45*(L+1)^2 := by
    rw [Nat.pow_two,Nat.mul_left_comm 45]
    exact Nat.mul_le_mul (by omega) (by omega)
  have c : (L+1)^2 ≤ (L+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have d : L+1 ≤ (L+1)^2 := Nat.le_self_pow (by decide) _
  have f : fallback.cost ≤ fallback.cost*(L+1)^5 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  change limit L (indexWidth (3*L)) ≤ (36000+fallback.cost)*(L+1)^5
  rw [Nat.add_mul 36000]
  unfold limit overhead
  omega

end ATL.Complexity.ATSSNSAT.Input
