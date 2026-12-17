import ATL.Complexity.SATSlotScan

/-! With one slot, a blocking reply to the unanimous positive move
activates both guards. Any child satisfying this profile works for
every other digit assignment. -/
namespace ATL.Complexity.SATSingleVote
open Encoding SATSlotRule SATSlotCoverage TypeElimination Voting

def both : Guards := fun _ _ _ => true

variable (x : FormulaInput)
def Strong (z : RootProfile x.tree) := ∀ j : Index x,
  (∀ a : Fin x.players, (ownerOf x.tree j)[a.val] = true → z a = .inl j) ∧
  negativeMatch (ownerOf x.tree) z j

theorem strongest (one : (slots x.tree).length = 1) :
    ∃ z : RootProfile x.tree, Strong x z ∧ ∃ j : RootDigits x.tree,
      z = signedVotes (ownerOf x.tree) (by omega) j := by
  let i : Index x := ⟨0,by omega⟩
  have hm : 0 < (slots x.tree).length := by omega
  obtain ⟨j,h,n⟩ := blocking_reply (ownerOf x.tree) hm i (fun _ _ => ⟨i.val,by omega⟩)
  refine ⟨signedVotes (ownerOf x.tree) hm j,?_,j,rfl⟩
  intro k
  have eq : k = i := Fin.ext (by have := k.isLt; have := i.isLt; omega)
  subst k
  refine ⟨?_,n⟩
  intro a ha
  exact positive_digit _ _ _ _ _ (congrArg Fin.val (h a ha))

variable (z : RootProfile x.tree)

theorem guards (h : Strong x z) : Correct x both z := by
  intro g i _ j _
  exact ⟨iff_of_true rfl (h j).1,iff_of_true rfl (h j).2⟩

theorem weaker (h : Strong x z) (P Q : SATSlotRule.Row x)
    (m : Matches x.tree P Q z) (y : RootProfile x.tree) : Matches x.tree P Q y :=
  ⟨fun i p _ => m.positive i p (h i).1,fun i p _ => m.negative i p (h i).2⟩

theorem equivalent (one : (slots x.tree).length = 1) (h : Strong x z)
    (j : RootDigits x.tree) (eq : z = signedVotes (ownerOf x.tree) (by omega) j)
    (P : SATSlotRule.Row x) (rs : List (SATSlotRule.Row x)) :
    survivesNext x.tree P rs = (chooseSuccessor x.tree P z rs).isSome := by
  have hm : 0 < (slots x.tree).length := by omega
  apply Bool.eq_iff_iff.mpr
  rw [survivesNext_iff]
  constructor
  · intro all
    rw [eq]
    simpa only [selectChild,dif_pos hm] using all j
  · intro found k
    rw [selectChild,dif_pos hm,chooseSuccessor,List.isSome_find?,List.any_eq_true]
    rw [chooseSuccessor,List.isSome_find?,List.any_eq_true] at found
    obtain ⟨q,mem,m⟩ := found
    exact ⟨q,mem,decide_eq_true (weaker x z h P q (of_decide_eq_true m) _)⟩

end ATL.Complexity.SATSingleVote
