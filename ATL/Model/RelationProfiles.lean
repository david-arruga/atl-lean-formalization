import ATL.Model.RelationDecision
import ATL.Model.FiniteMoveArena

namespace ATL.RelationCheck
variable {q r p k : Nat}

open FiniteCGS
variable (G : FiniteCGS k q p) (mask : Fin k → Bool)

def side (mask : Fin k → Bool) (a : Fin k) := mask a = true

abbrev Profile (s : Fin q) := (a : Fin k) → Fin (G.moveCount s a)

def successors (s : Fin q) (h : Profile G s) :=
  (G.sideProfiles (fun a => !(mask a)) s).map fun j =>
    G.transition s fun a => if mask a then h a else j a

def proposals (s : Fin q) := (G.sideProfiles mask s).map (successors G mask s)

theorem represents_move (s : Fin q) (h : Profile G s)
    (m : G.toModel.CoalitionMove (side mask) s) (hm : G.toModel.Compatible (side mask) s m h) :
    Describes G.toModel (side mask) s m (successors G mask s h) := by
  intro u
  rw [successors,List.mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    refine ⟨fun a => if mask a then h a else j a,?_,rfl⟩
    intro a ha
    exact (if_pos (show mask a = true from ha)).trans (hm a ha)
  · rintro ⟨j,agree,rfl⟩
    obtain ⟨r,hr,covers⟩ := G.side_covers (fun a => !(mask a)) s j
    refine ⟨r,hr,congrArg (G.transition s) ?_⟩
    funext a
    cases e : mask a with
    | false => simpa [e] using covers a (by simp [e])
    | true => exact (hm a e).trans (agree a e).symm

theorem faithful (s : Fin q) :
    Faithful G.toModel (side mask) s (proposals G mask s) where
  sound := by
    intro x hx
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨fun a _ => h a,represents_move G mask s h _ (fun _ _ => rfl)⟩
  complete := by
    intro m
    obtain ⟨j,hj⟩ := G.toModel.exists_completion _ s m
    obtain ⟨h,hh,hc⟩ := G.side_covers mask s j
    exact ⟨_,List.mem_map.mpr ⟨h,hh,rfl⟩,
      represents_move G mask s h m (fun a ha => (hc a ha).trans (hj a ha))⟩

theorem proposal_mass (s : Fin q) :
    mass (proposals G mask s) = actionProduct (G.moveCount s) := by
  simp only [mass,proposals,List.map_map,Function.comp_def,successors,List.length_map,
    List.map_const',List.sum_replicate_nat,side_length,product_split]

def prepare (labels : ∀ s, DecidablePred (G.label s)) : Table q p :=
  ⟨Vector.ofFn fun s => Vector.ofFn fun a => @decide (G.label s a) (labels s a),
   Vector.ofFn (proposals G mask)⟩

theorem prepared (labels : ∀ s, DecidablePred (G.label s)) :
    Represents G.toModel (side mask) (prepare G mask labels) where
  labels := by simp [Table.bit,prepare,toModel]
  menus := by
    intro s
    simpa [Table.menu,prepare] using faithful G mask s

end ATL.RelationCheck
