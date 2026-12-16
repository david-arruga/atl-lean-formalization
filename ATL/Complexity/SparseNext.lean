import ATL.Complexity.SparseTemporal

/-! Materialize one conjunction per vertex before testing proposals.
Looking up the same pending vertex twice never repeats its universal scan. -/
namespace ATL.Complexity.SparseNext
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open Attractor.Indexed DenseArena
variable (T : Fin q → Bool)
def applyGraph {n : Nat} (es : WorklistMap.Edges n) (cap : q ≤ n) : Vector Bool q :=
  let g := build es
  let ok := Vector.ofFn fun i : Fin n => (g.succ i).all (SparseSolve.target T)
  Vector.ofFn fun s : Fin q => (g.succ ⟨s.val,Nat.lt_of_lt_of_le s.isLt cap⟩).any fun j => ok[j.val]

def region := applyGraph T (SparseGraph.edges S a) (Nat.le_add_right ..)

theorem adj (x : Vertex S a) (j : Id S a) :
    j ∈ (build (DenseEdges.edges S a)).succ (number S a x) ↔
      (arena G C).Edge x (vertex S a j) := by
  rw [WorklistMap.adjacent,DenseEdges.adjacent,decode]

theorem original (s : Fin q) (y : Vertex S a) :
    (arena G C).Edge (.original s) y ↔ ∃ m, Node.pending s m = y := by
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨j false,rfl⟩
  · rintro ⟨m,rfl⟩; exact ⟨(fun | false => m | true => ()),rfl⟩

theorem pendingEdge (s : Fin q) (m : Game.CoalitionMove G C s) (y : Vertex S a) :
    (arena G C).Edge (.pending s m) y ↔
      ∃ t, Game.moveOutcome G C s m t ∧ Node.original t = y := by
  constructor
  · rintro ⟨j,rfl⟩; exact ⟨(j true).val,(j true).property,rfl⟩
  · rintro ⟨t,h,rfl⟩; exact ⟨(fun | false => () | true => ⟨t,h⟩),rfl⟩

theorem correct (s : Fin q) :
    (region S a T)[s.val] = true ↔ Game.cpre G C (fun i => T i = true) s := by
  rw [region,SparseGraph.exact]
  simp only [applyGraph,Vector.getElem_ofFn,List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨j,h,g⟩
    obtain ⟨m,e⟩ := (original S a s _).mp ((adj S a (.original s) j).mp h)
    refine ⟨m,fun u ok => ?_⟩
    have z := g (number S a (.original (S.transition s u))) (by
      rw [WorklistMap.adjacent,DenseEdges.adjacent,← e,decode,pendingEdge]
      exact ⟨_,⟨u,ok,rfl⟩,rfl⟩)
    simp [SparseSolve.target,number] at z
    exact z
  · rintro ⟨m,h⟩
    refine ⟨number S a (.pending s m),(adj S a (.original s) _).mpr ?_,?_⟩
    · rw [decode,original]; exact ⟨_,rfl⟩
    · intro j e
      rw [adj,pendingEdge] at e
      obtain ⟨t,⟨u,ok,rfl⟩,v⟩ := e
      rw [← encode S a j,← v]
      simpa [SparseSolve.target,number] using h u ok

end ATL.Complexity.SparseNext
