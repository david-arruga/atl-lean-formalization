import ATL.Complexity.SparseGraph
import ATL.Model.NumberedUntil

/-! A single counter solve using the emitted bound and edge endpoints.
Ownership and targets use only the original-state cutoff. -/
namespace ATL.Complexity.SparseSolve
open Encoding Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)
local notation "C" => (fun i => a i = true)
local notation "G" => S.toModel.toGame

open Attractor.Indexed DenseArena
variable (player : Bool) (T : Fin q → Bool)
def owner {n : Nat} (q : Nat) (player : Bool) (i : Fin n) :=
  if i.val < q then !player else player
def target {n : Nat} (i : Fin n) := if h : i.val < q then T ⟨i.val,h⟩ else false

def region (z : SparseArena.Output) (cap : q ≤ z.limit)
    (ok : ∀ e ∈ z.first ++ z.second, e.1 < z.limit ∧ e.2 < z.limit) : Vector Bool q :=
  let es := SparseGraph.bounded z.limit (z.first ++ z.second) ok
  let r := solve es (owner q player) (target T)
  Vector.ofFn fun i => r.counters.seen ⟨i.val,Nat.lt_of_lt_of_le i.isLt cap⟩

def compute := region player T (SparseArena.run a S)
  (by rw [(SparseArena.bounds a S).2.2]; omega) (SparseEdges.inRange S a)

theorem atState (s : Fin q) :
    (compute S a player T)[s.val] =
    (solve (DenseEdges.edges S a) (owner q player) (target T)).counters.seen (Fin.castAdd _ s) := by
  have helper (n : Nat) (l : List SparseArena.Edge) (cap : q ≤ n)
      (ok : ∀ e ∈ l, e.1 < n ∧ e.2 < n)
      (lim : n = q + ProposalBlocks.total (ProposalMove.width S a))
      (eq : l = (DenseEdges.edges S a).map (SparseEdges.forget S a)) :
      (solve (SparseGraph.bounded n l ok) (owner q player) (target T)).counters.seen
        ⟨s.val,Nat.lt_of_lt_of_le s.isLt cap⟩ =
      (solve (DenseEdges.edges S a) (owner q player) (target T)).counters.seen (Fin.castAdd _ s) := by
    subst n; subst l
    rw [show SparseGraph.bounded _ _ ok = DenseEdges.edges S a from SparseGraph.restore _ _]
    rfl
  simp only [compute,region,Vector.getElem_ofFn]
  exact helper _ _ (by rw [(SparseArena.bounds a S).2.2]; omega) (SparseEdges.inRange S a)
    (SparseArena.bounds a S).2.2 (SparseEdges.exact S a)

theorem work :
    let es := SparseGraph.edges S a
    let r := solve es (owner q player) (target T)
    visits (build es) r.expanded ≤ 2*S.transitionCount ∧ r.pops ≤ 4*S.transitionCount := by
  rw [SparseGraph.exact]
  obtain ⟨_,v,b⟩ := solve_work (DenseEdges.edges S a) (owner q player) (target T)
  rw [DenseEdges.length] at v b
  have h := DenseArena.size S a
  exact ⟨v,by omega⟩

end ATL.Complexity.SparseSolve
