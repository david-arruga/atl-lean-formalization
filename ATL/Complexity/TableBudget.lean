import ATL.Complexity.GraphBudget

/-! Specialize the graph budgets to any shared row directory read
under any guard. Stopping outside the guard preserves the table volume. -/
namespace ATL.Complexity.TableBudget
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SharedGraph
variable (a : Fin x.players.val → Bool) (P : Fin x.states.val → Bool)
local notation "M" => x.game.transitionCount
local notation "Z" => SharedArena.emit (spec x) a P

def count (z : SparseArena.Output) := (z.first ++ z.second).length
def cost (z : SparseArena.Output) := 9*z.limit+24*count z+6

theorem size : (Z).limit ≤ 2*M ∧ count Z = 2*M := by
  rw [SharedArena.stopped,count,List.length_append,SparseEdges.length,
    (SparseArena.bounds ..).2.2]
  exact ⟨DenseArena.size _ _,rfl⟩

theorem bounds :
    let z := Z
    let h := (ready x).valid a P
    let es := SparseGraph.bounded z.limit (z.first ++ z.second) h.endpoints
    z.limit + es.length ≤ 4*M ∧
    GraphBudget.next es h.capacity ≤ 38*M+2 ∧ cost z ≤ 66*M+6 := by
  dsimp only
  have f := DenseArena.states x.game
  obtain ⟨l,e⟩ := size x a P
  have h : Fits Q Z := (ready x).valid a P
  let es := SparseGraph.bounded (Z).limit ((Z).first ++ (Z).second) h.endpoints
  have d : es.length = count Z := by simp [es,count,SparseGraph.bounded]
  have z := GraphBudget.nextBound es h.capacity
  change (Z).limit + es.length ≤ 4*M ∧ GraphBudget.next es h.capacity ≤ 38*M+2 ∧ _
  unfold cost
  omega

end ATL.Complexity.TableBudget
