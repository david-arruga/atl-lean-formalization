import ATL.Encoding.RelationGroupList

/-! A contiguous split can change strategic next, even with no
duplicates, no empty actions, and the correct group sizes. -/
namespace ATL.Encoding.Listed.Relation.VM.Group.Witness
open Forward RelationCheck

def row : GameRow 3 1 8 where
  labels := #v[false]
  menus := fun _ => ⟨2,by decide⟩
  next j := ⟨4*(j 0).val+2*(j 1).val+(j 2).val,by
    have a : (j 0).val < 2 := (j 0).isLt
    have b : (j 1).val < 2 := (j 1).isLt
    have c : (j 2).val < 2 := (j 2).isLt
    omega⟩

def game : Bare.Game :=
  ⟨⟨3,by decide⟩,⟨1,by decide⟩,⟨8,by decide⟩,⟨0,by decide⟩,fun _ => row⟩

def coalition (i : Fin 3) := i != 1
def correct := groups (mask coalition) (lines row)
def contiguous := [[0,1],[2,3],[4,5],[6,7]]
def forces (l : List (List Nat)) := l.any fun ys => ys.all fun i => i < 2

theorem interleaving :
    correct = [[0,2],[1,3],[4,6],[5,7]] ∧
    correct.map List.length = contiguous.map List.length ∧
    forces correct = false ∧ forces contiguous = true := by decide

theorem separates :
    forces ((proposals (Bare.attach game).game coalition ⟨0,by decide⟩).map (List.map Fin.val)) =
      false ∧ forces contiguous = true := by
  exact ⟨(congrArg forces (result game coalition ⟨0,by decide⟩)).symm.trans
    interleaving.2.2.1,interleaving.2.2.2⟩

def G := (Bare.attach game).game.toModel

theorem no_move :
    ¬ ∃ m : G.CoalitionMove (side coalition) ⟨0,by decide⟩,
      ∀ t, G.moveOutcome (side coalition) ⟨0,by decide⟩ m t → t.val < 2 := by
  rintro ⟨m,h⟩
  let s : Fin game.states.val := ⟨0,by decide⟩
  obtain ⟨xs,hx,d⟩ := (faithful (Bare.attach game).game coalition s).complete m
  have a : forces ((proposals (Bare.attach game).game coalition s).map (List.map Fin.val)) = true := by
    refine List.any_eq_true.mpr ⟨xs.map Fin.val,List.mem_map.mpr ⟨xs,hx,rfl⟩,?_⟩
    apply List.all_eq_true.mpr
    intro n e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp e
    exact decide_eq_true (h t ((d t).mp ht))
  exact Bool.false_ne_true (separates.1.symm.trans a)

end ATL.Encoding.Listed.Relation.VM.Group.Witness
