import ATL.Complexity.SparseEdges
import ATL.Complexity.WorklistMap

/-! Convert numeric edges into bounded endpoints. Both the vertex
count and endpoints are taken from the sparse output. -/
namespace ATL.Complexity.SparseGraph
open SparseArena DenseArena

def bounded (n : Nat) (l : List Edge) (h : ∀ e ∈ l, e.1 < n ∧ e.2 < n) :
    WorklistMap.Edges n :=
  l.pmap (fun e p => (⟨e.1,p.1⟩,⟨e.2,p.2⟩)) h

theorem restore {n : Nat} (l : WorklistMap.Edges n)
    (h : ∀ e ∈ l.map (fun p => (p.1.val,p.2.val)), e.1 < n ∧ e.2 < n) :
    bounded n (l.map (fun p => (p.1.val,p.2.val))) h = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons] at h
    simp only [bounded,List.map_cons,List.pmap_cons]
    exact congrArg (p :: ·) (ih _)

variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
def edges : List (Id S a × Id S a) :=
  let z := run a S
  bounded _ (z.first ++ z.second) (by
    intro e h
    have u := SparseEdges.inRange S a e h
    rwa [(bounds a S).2.2] at u)

theorem exact : edges S a = DenseEdges.edges S a := by
  have helper (l : List Edge) (eq : l = (DenseEdges.edges S a).map (SparseEdges.forget S a))
      (h : ∀ e ∈ l, e.1 < q + ProposalBlocks.total (ProposalMove.width S a) ∧
        e.2 < q + ProposalBlocks.total (ProposalMove.width S a)) :
      bounded _ l h = DenseEdges.edges S a := by
    subst l
    exact restore _ _
  exact helper _ (SparseEdges.exact S a) _

end ATL.Complexity.SparseGraph
