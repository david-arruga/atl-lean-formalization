import ATL.Encoding.ListedProjectCursor

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

variable {k p q : Nat}
open Selection Header Radix

theorem breakdown (xs : List (List (Fin q))) (i : Fin xs.length) :
    charge xs i.val = xs.length + traverse xs + 4 +
      (lookup xs i.val).2 + 4*(build i.val).digits.length := by
  rw [exact_price xs _ i.isLt]
  simp only [charge,time,cost,full xs _ _ (value_build i.val) i.isLt,down_visits,price]
  omega

theorem field_bound (x : List (Fin q)) : fieldTime x + 2 ≤ 4*(field x).length := by
  rw [field,proposal_length,fieldTime,Nat.mul_add x.length,Nat.mul_left_comm x.length 2,
    Nat.mul_add x.length,Nat.mul_one]
  omega

theorem traversal (xs : List (List (Fin q))) :
    traverse xs + xs.length ≤ 4*(rest xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := field_bound x
    unfold traverse rest at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem charge_bound (xs : List (List (Fin q))) (i : Fin xs.length) :
    charge xs i.val ≤ 11*(menuBits xs).length := by
  rw [breakdown,exact_price xs _ i.isLt,menuBits,List.length_append,putHeader_length]
  have := traversal xs
  have := linear i.val
  have := size_build i.val
  omega

theorem linear_cursor (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :
    elapsed r j as ≤ 11*(directory r as).length := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have h := charge_bound (r.moves a) (j a)
    unfold elapsed directory at *
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    omega

theorem bound (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :
    ticks r j as ≤ 24*(directory r as).length+4 := by
  have := linear_cursor r j as
  unfold ticks
  omega

/-- All indices, including overlong padded registers and exhaustion.
There can be at most one final borrow across the full width. -/
theorem arbitrary (xs : List (List (Fin q))) (u : Word) :
    2*duration xs u ≤ 14*(menuBits xs).length + 6*u.length := by
  have v := traversal xs
  have d : (seek xs u).2.1 ≤ 2*xs.length + u.length := by
    suffices (seek xs u).2.1 + ones u ≤ 2*xs.length + u.length by omega
    clear v
    induction xs generalizing u with
    | nil =>
      simp only [seek,List.length_nil]
      induction u with
      | nil => exact Nat.le_refl _
      | cons b u ih => cases b <;> simp [ones] at * <;> omega
    | cons x xs ih =>
      rw [seek,List.length_cons]
      split <;> dsimp only
      · rename_i h
        rw [zero_weight u ((pred_value u).1.mp h)]
        have := (pred_cost u).2
        omega
      · rename_i h
        have := pred_potential u (Nat.pos_of_ne_zero (mt (pred_value u).1.mpr h))
        have t := ih (predDigits u).1
        rw [(pred_cost u).1] at t
        omega
  have := (limited xs u _ rfl).2
  have b : (found xs u).toNat ≤ 1 := by cases found xs u <;> decide
  simp only [duration,time,cost,menuBits,List.length_append,putHeader_length,List.length_nil]
  omega

end ATL.Encoding.Listed.Wire.Pull.Project
