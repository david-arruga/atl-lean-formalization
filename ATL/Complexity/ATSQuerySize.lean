import ATL.Complexity.ATSQueryCorrect
import ATL.Complexity.ATSClauseCNFChain

/-! Exact clause and occurrence counts, including every repeated
entry. These bounds require no singleton or irredundancy proof. -/
namespace ATL.Complexity.ATSQuery
open Encoding ATSClauses.CNF

variable {k p q m : Nat} (r : Listed.Row k p q)
    (c : Fin k → Bool) (u : Fin q → Bool)

private theorem occ_append (f g : Form m) :
    occurrences (f ++ g) = occurrences f + occurrences g := by
  simp [occurrences]

private theorem readBack {α : Type} (xs : List α) :
    (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    rw [List.getElem_map,List.getElem_finRange]
    rfl

theorem player_length (a : Fin k) :
    (player r c a).length = Listed.mass (r.moves a) + 1 := by
  simp only [player,List.length_cons,List.length_flatMap,List.length_map,Listed.mass]
  have e := congrArg (List.map List.length) (readBack (r.moves a))
  rw [List.map_map] at e
  exact congrArg Nat.succ (congrArg List.sum e)

private theorem occ_pairs (a : Fin k) (is : List (Choice r a)) :
    occurrences (is.flatMap fun i => ((r.moves a).get i).map (incidence r c a i)) =
    2 * (is.flatMap fun i => ((r.moves a).get i).map (incidence r c a i)).length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,occ_append,List.length_append,ih]
    have e : occurrences (((r.moves a).get i).map (incidence r c a i)) =
        ((r.moves a).get i).length * 2 := by
      simp only [occurrences,List.map_map,Function.comp_def,incidence,List.length_cons,
        List.length_nil,List.map_const',List.sum_replicate_nat]
    rw [e,List.length_map]
    omega

theorem player_occurrences (a : Fin k) :
    occurrences (player r c a) = (r.menus a).val + 2 * Listed.mass (r.moves a) := by
  have e := player_length r c a
  rw [player,List.length_cons] at e
  rw [player]
  change (chooseClause r a).length + occurrences _ = _
  rw [occ_pairs,chooseClause,List.length_map,List.length_finRange]
  simp only [Listed.Row.menus]
  omega

private theorem player_totals (as : List (Fin k)) :
    (as.flatMap (player r c)).length =
      as.length + (as.map fun a => Listed.mass (r.moves a)).sum ∧
    occurrences (as.flatMap (player r c)) =
      (as.map fun a => (r.menus a).val).sum + 2 * (as.map fun a => Listed.mass (r.moves a)).sum := by
  induction as with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    rw [List.flatMap_cons,List.length_append,occ_append,player_length,player_occurrences,
      ih.1,ih.2]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

private theorem occ_bad :
    occurrences ((bad u).map (prevent r)) = k*(bad u).length := by
  simp only [occurrences,List.map_map,Function.comp_def,prevent,List.length_map,
    List.length_finRange,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem size :
    (formula r c u).length = k + r.weight + (bad u).length ∧
    occurrences (formula r c u) =
      Listed.choices r.menus + 2*r.weight + k*(bad u).length := by
  have e := player_totals r c (List.finRange k).reverse
  simp only [List.map_reverse,List.sum_reverse,List.length_reverse,List.length_finRange] at e
  rw [formula,List.length_append,occ_append,e.1,e.2,List.length_map,occ_bad]
  exact ⟨rfl,rfl⟩

end ATL.Complexity.ATSQuery
