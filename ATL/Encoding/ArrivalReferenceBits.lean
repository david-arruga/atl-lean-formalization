import ATL.Encoding.ArrivalSlices

/-! Hit references are already present in the input, in exactly the right
order and at the right width. Starts require the identity directory. -/
namespace ATL.Encoding.Listed.Forward.Slices
open Block
variable {k p q : Nat} (x : GameInput)

def references (q : Nat) (rs : List (Part k p)) :=
  (List.finRange q).flatMap (Field.dest q).bits ++ rs.flatMap Part.dest

theorem fields (r : GameRow k p q) :
    (strip r).dest = ((fullProfiles r.menus).map r.next).flatMap (Field.dest q).bits := by
  rw [strip,List.flatMap_map]
  exact tableBlock_order _ _

theorem list_eq :
    references x.states.val (parts x) =
      (Cache.targets x (Cache.batches x (Direct.first x))).flatMap (Field.dest x.states.val).bits := by
  simp only [references,parts,Cache.targets,Cache.batches,List.flatMap_append,List.flatMap_map,
    List.flatMap_assoc,fields,Cache.destinations_eq]

theorem reference_eq (t : Fin x.game.copies.length) :
    Field.pack (Cache.targets x (Cache.batches x (Direct.first x)))
      (Cache.target_length x (Direct.first x)) t = project x t := by
  have e := Cache.targets_eq x (Direct.first x)
  simp only [Field.pack,Vector.getElem_mk,List.getElem_toArray]
  rw [List.getElem_of_eq e,List.getElem_map]
  rfl

theorem copied :
    references x.states.val (parts x) =
      (Shared.refs x.game.copies.length x.states.val).bits (project x) := by
  rw [list_eq]
  have e := Field.map_pack (Cache.targets x (Cache.batches x (Direct.first x)))
    (Cache.target_length x (Direct.first x))
  rw [funext (reference_eq x)] at e
  rw [← e,List.flatMap_map]
  rfl

theorem copied_length :
    (references x.states.val (parts x)).length =
      (x.states.val+x.game.transitionCount)*indexWidth x.states.val := by
  rw [copied,Shared.ref_length,x.game.length_copies]

theorem hit_length :
    ((parts x).flatMap Part.dest).length = x.game.transitionCount*indexWidth x.states.val := by
  have e := copied_length x
  rw [references,List.length_append,Nat.add_mul] at e
  have starts : ((List.finRange x.states.val).flatMap (Field.dest x.states.val).bits).length =
      x.states.val * indexWidth x.states.val := by
    rw [ProfileRank.length_fixed _ _ (indexWidth x.states.val),List.length_finRange]
    intro i
    simp [Field.dest,index,putIndex_length]
  rw [starts] at e
  exact Nat.add_left_cancel e

end ATL.Encoding.Listed.Forward.Slices
