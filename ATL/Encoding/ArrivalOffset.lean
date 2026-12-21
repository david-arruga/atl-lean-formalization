import ATL.Encoding.ArrivalSharedSize
import ATL.Encoding.ProfileRank

/-! Address a hit by a row prefix and a mixed-radix position. -/
namespace ATL.Encoding.Listed.Forward.Direct
variable (x : GameInput)

def base (s : State x) := x.states.val +
  (((List.finRange x.states.val).take s.val).map fun t => entries (x.rows t).menus).sum

private theorem index {u : x.game.toModel.Copy} {i : Nat}
    (h : x.game.copies[i]? = some u) : (x.game.number u).val = i := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  subst u
  exact congrArg Fin.val (x.game.number_lookup ⟨i,hi⟩)

theorem initial (s : State x) : (x.game.number (.start s)).val = s.val := by
  apply index
  rw [FiniteCGS.copies,List.getElem?_append_left (by simp),
    List.getElem?_map,List.getElem?_eq_getElem (by simp),List.getElem_finRange]
  rfl

theorem hit (s : State x) (j : Joint (x.rows s).menus) :
    (x.game.number (.hit s j)).val = base x s + ProfileRank.rank (x.rows s).menus j := by
  let chunk := fun t : State x => (fullProfiles (x.rows t).menus).map
    (fun (l : Joint (x.rows t).menus) => Model.Copy.hit (M := x.game.toModel) t l)
  have size (a : List (State x)) : (a.flatMap chunk).length =
      (a.map fun t => entries (x.rows t).menus).sum := by
    simp only [List.length_flatMap,chunk,List.length_map,fullProfiles_length]
  obtain ⟨a,b,e,h⟩ := ProfileRank.split_fin s
  have off : base x s = x.states.val + (a.flatMap chunk).length := by
    rw [base,e,← h,List.take_left,size]
  have localEntry : (chunk s)[ProfileRank.rank (x.rows s).menus j]? =
      some (Model.Copy.hit (M := x.game.toModel) s j) := by
    unfold chunk
    rw [List.getElem?_map,ProfileRank.at_rank]
    rfl
  apply index
  let starts := (List.finRange x.states.val).map (Model.Copy.start (M := x.game.toModel))
  have startLen : starts.length = x.states.val := by simp [starts]
  change (starts ++ (List.finRange x.states.val).flatMap chunk)[_]? = _
  have pre : x.states.val + (a.flatMap chunk).length = (starts ++ a.flatMap chunk).length := by rw [List.length_append,startLen]
  rw [off,e,List.flatMap_append,List.flatMap_cons,← List.append_assoc,
    pre,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left,List.getElem?_append_left
      (List.getElem?_eq_some_iff.mp localEntry).choose]
  exact localEntry

def address (s : State x) (j : Joint (x.rows s).menus) : Id x :=
  ⟨base x s + ProfileRank.rank (x.rows s).menus j,
    by rw [← hit]; exact (x.game.number _).isLt⟩

theorem address_eq (s : State x) (j : Joint (x.rows s).menus) :
    address x s j = x.game.number (.hit s j) := Fin.ext (hit x s j).symm

end ATL.Encoding.Listed.Forward.Direct
