import ATL.Complexity.SharedArena

/-! The execution interface contains data and a proof of well-formedness.
No reference game or joint-profile function is an argument to execution. -/
namespace ATL.Complexity.SharedGraph
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SparseArena

structure Fits (q : Nat) (z : Output) : Prop where
  capacity : q ≤ z.limit
  endpoints : ∀ e ∈ z.first ++ z.second, e.1 < z.limit ∧ e.2 < z.limit

structure Ready (k q p : Nat) where
  data : Table q p
  valid : ∀ (a : Fin k → Bool) (P : Fin q → Bool), Fits q (SharedArena.emit data a P)

theorem fits (S : FiniteCGS k q p) (a : Fin k → Bool) : Fits q (run a S) :=
  ⟨by rw [(bounds a S).2.2]; omega,SparseEdges.inRange S a⟩

def ready : Ready K Q x.atoms.val where
  data := spec x
  valid a P := by rw [SharedArena.stopped]; exact fits _ _

def next (T : Fin q → Bool) (z : Output) (h : Fits q z) :=
  SparseNext.applyGraph T (SparseGraph.bounded z.limit (z.first ++ z.second) h.endpoints) h.capacity

theorem next_eq (S : FiniteCGS k q p) (a : Fin k → Bool) (T : Fin q → Bool) :
    next T (run a S) (fits S a) = SparseNext.region S a T := by
  have aux (n : Nat) (l : List Edge) (cap : q ≤ n)
      (ok : ∀ e ∈ l, e.1 < n ∧ e.2 < n)
      (lim : n = q + ProposalBlocks.total (ProposalMove.width S a))
      (eq : l = (DenseEdges.edges S a).map (SparseEdges.forget S a)) :
      SparseNext.applyGraph T (SparseGraph.bounded n l ok) cap = SparseNext.region S a T := by
    subst n; subst l
    rw [show SparseGraph.bounded _ _ ok = DenseEdges.edges S a from SparseGraph.restore _ _,
      SparseNext.region,SparseGraph.exact]
  exact aux _ _ (fits S a).capacity (fits S a).endpoints (bounds a S).2.2 (SparseEdges.exact S a)

def solve (player : Bool) (T : Fin q → Bool) (z : Output) (h : Fits q z) :=
  SparseSolve.region player T z h.capacity h.endpoints

theorem solve_eq (S : FiniteCGS k q p) (a : Fin k → Bool) (player : Bool) (T : Fin q → Bool) :
    solve player T (run a S) (fits S a) = SparseSolve.compute S a player T := rfl

end ATL.Complexity.SharedGraph
