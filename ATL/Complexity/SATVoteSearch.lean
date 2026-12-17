import ATL.Complexity.SATVoteMatch

/-! All profiles, including the sole profile when the slot list is empty. -/
namespace ATL.Complexity.SATVoteSearch
open Encoding SATIntervals SATVoteSlots SATVoteDecode SATVoteDigits TypeElimination.Voting
variable {n p : Nat}

def child (n : Nat) (ss parent : List Word) (rows : List (List Word)) (ds : List Nat) :=
  if ss.isEmpty then rows.head?.isSome else
    let v := sign n ss ds
    rows.any fun w => SATVoteMatch.run ss.length ss parent w v

def scan (n m : Nat) (ss parent : List Word) (rows : List (List Word)) :=
  let k := m+m+1
  (List.finRange (k^n)).all fun i => child n ss parent rows (digits k n i.val)

variable (f : InputFormula n p) (u : List (InputFormula n p)) (rs : List (List (InputFormula n p)))

theorem exists_child (j : RootDigits f) :
    child n ((slots f).map code) (u.map payload) (rs.map (List.map payload)) (values j) =
      (selectChild f u rs j).isSome := by
  unfold selectChild
  split
  · rename_i h
    unfold child
    have ne : ((slots f).map code).isEmpty = false := by simp; intro e; simp [e] at h
    rw [ne,if_neg (by decide)]
    simp only [signed (slots f) h,chooseSuccessor,List.isSome_find?,List.any_map]
    congr 1
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,SATVoteMatch.exact_match,decide_eq_true_eq]
    rfl
  · rename_i h
    have e : slots f = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases rs <;> simp [child,e]

theorem agrees :
    scan n ((slots f).map code).length ((slots f).map code)
      (u.map payload) (rs.map (List.map payload)) = survivesNext f u rs := by
  rw [List.length_map]
  unfold scan survivesNext
  dsimp only
  congr 1
  funext i
  rw [decode (by omega),exists_child]

end ATL.Complexity.SATVoteSearch
