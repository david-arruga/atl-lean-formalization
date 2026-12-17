import ATL.Complexity.SATWitnessDirections

/-! A child must satisfy the signed obligations and have a set bit
in the previous layer. The parent is always read from the live bank. -/
namespace ATL.Complexity.SATWitnessChildren
open Encoding TypeElimination.Voting SATProfileDirect SATWitnessDirections

variable (x : FormulaInput) (e : Eventuality x.players x.atoms)
  (rs : List (SATSlotRule.Row x)) (prev : Word) (i : Fin rs.length)

def read (u : Word) (k : Nat) := u[k]?.getD false
def bank := ((List.finRange rs.length).filter fun j => read prev j.val).map fun j => rs[j.val]
def child := SATProfileSearch.test x rs[i.val] (bank x rs prev)

theorem one (hm : 0 < (slots x.tree).length) (d : RootDigits x.tree) :
    child x rs prev i (SATVoteDigits.values d) =
    ((List.finRange rs.length).any fun j =>
      decide (Matches x.tree rs[i.val] rs[j.val] (direct hm d)) && read prev j.val) := by
  rw [child,SATProfileSearch.one x _ _ hm,chooseSuccessor,List.isSome_find?]
  apply Bool.eq_iff_iff.mpr
  simp only [bank,List.any_eq_true,List.mem_map,List.mem_filter,List.mem_finRange,
    true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨j,h,rfl⟩,q⟩
    exact ⟨j,q,h⟩
  · rintro ⟨j,q,h⟩
    exact ⟨_,⟨j,h,rfl⟩,q⟩

theorem nonempty : (selected x e).isEmpty = (Eventuality.directions x.tree e).isEmpty := by
  have h := exists_iff x e (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  cases a : selected x e <;> cases b : Eventuality.directions x.tree e <;> simp_all

theorem every : (selected x e).all (child x rs prev i) =
    ((Eventuality.directions x.tree e).all fun v => (List.finRange rs.length).any fun j =>
      decide (Matches x.tree rs[i.val] rs[j.val] v) && read prev j.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true,List.all_eq_true]
  have h := exists_iff x e (fun ds => child x rs prev i ds ≠ true)
    (fun v => ((List.finRange rs.length).any fun j =>
      decide (Matches x.tree rs[i.val] rs[j.val] v) && read prev j.val) ≠ true)
    (fun hm d => by rw [one x rs prev i hm d])
  simpa [not_and] using not_congr h

end ATL.Complexity.SATWitnessChildren
