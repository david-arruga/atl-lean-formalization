import ATL.Encoding.RelationLimited
import ATL.Model.OrdinaryMatching

namespace ATL.Encoding.Listed.Serial
open ATL.Encoding.Listed.Relation
variable {p : Block.Positive} {q r : Nat}


/-- A pointed finite serial graph, with one list of successors per vertex.
Repeated edges are allowed and charged. -/
structure Graph (p : Block.Positive) (q : Nat) where
  start : Fin q
  labels : Fin q → Vector Bool p.val
  next : Fin q → List (Fin q)
  serial : ∀ s, 0 < (next s).length

def one : Block.Positive := ⟨1,by decide⟩

variable (X : Graph p q)

def board : Board one p q where
  start := X.start
  rows s := {
    labels := X.labels s
    moves := fun _ => (X.next s).map (fun t => [t])
    positive := fun _ => by simpa using X.serial s }

abbrev act (s : Fin q) := ((board X).rows s).Profile

def first : Fin one.val := ⟨0,one.property⟩

theorem chosen (s : Fin q) (j : act X s) :
    ∃ t ∈ X.next s, ∀ u, ((board X).rows s).common j u ↔ u = t := by
  let row := (board X).rows s
  have h : (row.moves first).get (j first) ∈ (X.next s).map (fun t => [t]) :=
    List.get_mem _ _
  obtain ⟨t,ht,e⟩ := List.mem_map.mp h
  refine ⟨t,ht,fun u => ⟨fun g => List.mem_singleton.mp (e.symm ▸
    (show u ∈ (row.moves first).get (j first) from g first)),?_⟩⟩
  rintro rfl a
  have eq : a = first := @Subsingleton.elim (Fin 1) _ _ _
  subst a
  change u ∈ (row.moves first).get (j first)
  rw [← e]
  simp

theorem valid : Valid (board X) := by
  intro s j
  obtain ⟨t,_,e⟩ := chosen X s j
  exact ⟨t,e⟩

def model := ((source (board X)).system (valid X)).toModel

theorem edges (s t : Fin q) :
    Game.Edge (model X).toGame s t ↔ t ∈ X.next s := by
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨v,hv,h⟩ := chosen X s j
    have e := (h _).mp ((((board X).rows s).singleton (valid X s) s j _).mpr rfl)
    change ((board X).rows s).target s j ∈ X.next s
    rw [e]
    exact hv
  · intro ht
    let row := (board X).rows s
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp
      (show [t] ∈ row.moves first from List.mem_map.mpr ⟨t,ht,rfl⟩)
    let j : act X s := fun _ => i
    refine ⟨j,Eq.symm ((row.singleton (valid X s) s j t).mp ?_)⟩
    intro a
    change t ∈ (row.moves first).get i
    rw [hi]
    simp

end ATL.Encoding.Listed.Serial
