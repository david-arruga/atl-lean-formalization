import ATL.Model.ArrivalNumber
import ATL.Encoding.ListedSetSize

/-! Materialize the cells of the arrival construction as listed moves.
An identifier refers to a start or a full hit, never just its projection. -/
namespace ATL.Encoding.Listed.Forward
variable (x : GameInput)

abbrev State := Fin x.states.val
abbrev Player := Fin x.players.val
abbrev Id := x.game.CopyId
abbrev Act (s : State x) (a : Player x) := Fin (x.game.moveCount s a)

def project (t : Id x) := x.game.toModel.project (x.game.copies.get t)

def proposal (s : State x) (a : Player x) (i : Act x s a) :=
  ((x.game.jointProfiles s).filter fun j => decide (j a = i)).map fun (j : (b : Player x) → Act x s b) =>
    x.game.number (.hit s j)

theorem member (s : State x) (a : Player x) (i : Act x s a) (t : Id x) :
    t ∈ proposal x s a i ↔ x.game.toModel.cell s a i (x.game.copies.get t) := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨j,by exact of_decide_eq_true (p := (show Act x s a from j a) = i) (List.mem_filter.mp hj).2,(x.game.lookup_number _).symm⟩
  · rintro ⟨j,rfl,h⟩
    refine List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨x.game.mem_jointProfiles s j,by simp; rfl⟩,?_⟩
    rw [h,x.game.number_lookup]

theorem simple (s : State x) (a : Player x) :
    Sets.Simple ((List.finRange _).map (proposal x s a)) := by
  constructor
  · intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    apply List.Pairwise.map _ _ (List.Nodup.sublist List.filter_sublist (x.game.distinct_joint s))
    intro j l ne e
    have := x.game.number_inj e
    cases this
    exact ne rfl
  · rw [List.map_map]
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro i j ne e
    obtain ⟨u,h⟩ := x.game.toModel.cell_nonempty s a i
    let t := x.game.number u
    have hi : t ∈ proposal x s a i := (member x s a i t).mpr (by
      unfold t
      rw [x.game.lookup_number]
      exact h)
    have hj := ((Sets.same _ _).mp e t).mp hi
    exact ne (x.game.toModel.cell_unique ((member x s a i t).mp hi)
      ((member x s a j t).mp hj))

def row (s : State x) : Row x.players.val x.atoms.val x.game.copies.length where
  labels := (x.rows s).labels
  moves a := (List.finRange _).map (proposal x s a)
  positive a := by simpa using x.game.moves_pos s a

theorem arity (s : State x) (a : Player x) :
    ((row x s).menus a).val = x.game.moveCount s a := by simp [Row.menus,row]

def action (s : State x) (a : Player x) (i : Fin ((row x s).menus a).val) :=
  Fin.cast (arity x s a) i

theorem allows (s : State x) (a : Player x) (i : Fin ((row x s).menus a).val) (t : Id x) :
    (row x s).allows a i t ↔
      x.game.toModel.cell s a (action x s a i) (x.game.copies.get t) := by
  rw [← member]
  have he : ((row x s).moves a).get i = proposal x s a (action x s a i) := by
    change ((List.finRange _).map (proposal x s a))[i.val]'(by rw [List.length_map,List.length_finRange]; exact (action x s a i).isLt) = _
    rw [List.getElem_map, List.getElem_finRange]
    rfl
  exact iff_of_eq (congrArg (fun l => t ∈ l) he)

theorem resolves (s : State x) (j : (row x s).Profile) (t : Id x) :
    (row x s).common j t ↔
      t = x.game.number (.hit s (fun a => action x s a (j a))) := by
  letI : Nonempty (Fin x.players.val) := ⟨⟨0,x.players.property⟩⟩
  simp only [Row.common,allows]
  rw [x.game.toModel.cell_intersection s (fun a => action x s a (j a))]
  exact ⟨fun h => by rw [← h,x.game.number_lookup],fun h => by rw [h,x.game.lookup_number]⟩

def output : Source where
  players := x.players
  atoms := x.atoms
  states := ⟨x.game.copies.length, List.length_pos_of_mem (x.game.mem_copies (.start x.start))⟩
  start := x.game.number (.start x.start)
  rows t := row x (project x t)
  formula := x.formula

theorem valid : (output x).Valid := fun t j => ⟨_,resolves x (project x t) j⟩

theorem reduced : Sets.Reduced (output x) := fun t a => simple x (project x t) a

end ATL.Encoding.Listed.Forward
