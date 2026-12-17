import ATL.Complexity.SATVoteTape
import ATL.Complexity.IndexOrder

/-! Connect the binary counter to the dense base-k profile identifiers. -/
namespace ATL.Complexity.SATVoteOrder
open Encoding SATChoices IndexOrder

theorem fold_value (w : Word) (z : Nat) :
    w.foldl (fun a b => 2*a+b.toNat) z = 2^w.length*z+value w := by
  induction w using snoc_induction with
  | nil => simp [value]
  | append_singleton w b ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih,snoc]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.pow_succ,
      Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^w.length)]
    omega

theorem order (d : Nat) : (masks d).map value = List.range (2^d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [masks,List.map_append,List.map_map,List.map_map,Nat.pow_succ,Nat.mul_two,
      List.range_add,← ih,List.map_map]
    congr 1 <;> apply List.map_congr_left <;> intro w h <;>
      simp only [Function.comp_apply,value,List.foldl_cons] <;>
      rw [fold_value, width h] <;> simp [value]

theorem ids (q : Nat) : (List.finRange q).map Fin.val = List.range q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.range_succ,← ih]
    rfl

theorem trim (q d : Nat) (h : q ≤ 2^d) :
    ((masks d).map value).filter (fun i => decide (i < q)) =
      (List.finRange q).map Fin.val := by
  rw [order,ids]
  generalize 2^d = k at *
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero => exact List.filter_eq_self.mpr fun i hi => decide_eq_true (List.mem_range.mp hi)
  | succ r ih => rw [← Nat.add_assoc,List.range_succ,List.filter_append,ih (by omega)]; simp

theorem overhead (q : Nat) (h : 0 < q) : 2^indexWidth q ≤ 2*q := by
  by_cases e : q = 1
  · subst q; decide
  rw [indexWidth,Nat.pow_succ]
  have := Nat.log2_self_le (n := q-1) (by omega)
  omega

end ATL.Complexity.SATVoteOrder
