import ATL.Complexity.SATRankOrder

/-! The prefix length is exactly the semantic slot number. -/
namespace ATL.Complexity.SATRankIndex
open Encoding SATRankOrder SATSlotSite SATSlotCoverage SATVoteSlots TypeElimination.Voting
variable (x : FormulaInput) (i : Nat)

theorem one (g : Bool) (h : active x i g = true) : block x i = [word x i g] := by
  rw [SATRankOrder.split]
  cases g
  · have no : active x i true = false := by
      cases a : active x i true
      · rfl
      · rw [exclusive x i a] at h; contradiction
    simp [h,no]
  · simp [h,exclusive x i h]

theorem width : (block x i).length = (hit x i).toNat := by
  cases h : hit x i
  · simp [hit] at h
    simp [SATRankOrder.split,h]
  · rcases Bool.or_eq_true_iff.mp h with e|e <;> rw [one x i _ e] <;> rfl

theorem succ : rank x (i+1) = rank x i + (hit x i).toNat := by
  simp [rank,stream,List.range_succ,width]

theorem total : rank x (encodeFormula x).length = (slots x.tree).length := by
  rw [rank,SATRankOrder.ordered,List.length_map]

theorem lookup (g : Bool) (h : active x i g = true) :
    ((slots x.tree).map code)[rank x i]? = some (word x i g) := by
  obtain ⟨l,u⟩ := SATLocate.bounds x i (marked x i (legal x i g h).1)
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ (encodeFormula x).length)
  rw [← SATRankOrder.ordered,stream,e,List.range_add,List.flatMap_append,List.range_succ,
    List.flatMap_append,List.flatMap_singleton,one x i g h,List.append_assoc]
  rw [rank,stream,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem index (g : Bool) (h : active x i g = true) (j : Index x)
    (e : word x i g = request x j) : rank x i = j.val := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp (lookup x i g h)
  rw [List.length_map] at lt
  have v : request x ⟨rank x i,lt⟩ = request x j := by
    rw [List.getElem_map] at eq
    exact eq.trans e
  exact congrArg Fin.val (SATSlotCoverage.unique x _ _ v)

theorem count : rank x i = ((List.range i).filter (hit x)).length := by
  induction i with
  | zero => rfl
  | succ i ih => rw [succ,ih,List.range_succ]; cases h : hit x i <;> simp [h]

end ATL.Complexity.SATRankIndex
