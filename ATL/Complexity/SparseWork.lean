import ATL.Complexity.OutgoingWork

/-! A compositional bound on selected events, not a RAM simulation.
Charge all emitted ranks via prefix visits, the active directory scan,
edge occurrences, vertex slots, worklist events or full X scans, and
one vector of result cells per syntax occurrence. -/
namespace ATL.Complexity.SparseWork
open Encoding SparseEval
open Attractor.Indexed (solve visits build)
variable {k q p : Nat} (S : FiniteCGS k q p) (a : Fin k → Bool)

def arena :=
  let z := SparseArena.run a S
  z.visits + z.digits + (z.first.length + z.second.length) + z.limit

def temporal (player : Bool) (T : Fin q → Bool) :=
  let es := SparseGraph.edges S a
  let r := solve es (SparseSolve.owner q player) (SparseSolve.target T)
  arena S a + visits (build es) r.expanded + r.pops

theorem arenaBound : arena S a ≤ 7*S.transitionCount := by
  obtain ⟨v,d,e⟩ := SparseArena.bounds a S
  have f := DenseArena.size S a
  have g := SparseEdges.length S a
  dsimp only [arena]
  omega

theorem temporalBound (player : Bool) (T : Fin q → Bool) :
    temporal S a player T ≤ 13*S.transitionCount := by
  obtain ⟨u,v⟩ := SparseSolve.work S a player T
  have h := arenaBound S a
  dsimp only [temporal]
  omega

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "Tree" => InputFormula x.players.val x.atoms.val
local notation "M" => x.game.transitionCount

def events : Tree → Nat
  | .atom _ => Q
  | .neg f => events f + Q
  | .disj f g => events f + events g + Q
  | .next c f => events f + Q + arena x.game (read c) + OutgoingWork.nextWork x.game (read c)
  | .always c f => events f + Q +
      temporal x.game (read c) true (fun i => !read (eval x f) i)
  | .until c f g => events f + events g + Q +
      temporal (x.game.stopOutside (read (eval x f))) (read c) false (read (eval x g))

theorem bound (f : Tree) : events x f ≤ 14*M*f.decode.nodeCount := by
  have qle := DenseArena.states x.game
  induction f with
  | atom a | neg f ih | disj f g ih jh =>
    simp only [events,InputFormula.decode,Formula.nodeCount,Nat.mul_add,Nat.mul_one]; omega
  | next c f ih =>
    have u := arenaBound x.game (read c)
    have v := OutgoingWork.nextBound x.game (read c)
    simp only [events,InputFormula.decode,Formula.nodeCount,Nat.mul_add,Nat.mul_one]; omega
  | always c f ih =>
    have z := temporalBound x.game (read c) true (fun i => !read (eval x f) i)
    simp only [events,InputFormula.decode,Formula.nodeCount,Nat.mul_add,Nat.mul_one]; omega
  | «until» c f g ih jh =>
    have z := temporalBound (x.game.stopOutside (read (eval x f))) (read c) false (read (eval x g))
    rw [FiniteCGS.stopOutside_transitionCount] at z
    simp only [events,InputFormula.decode,Formula.nodeCount,Nat.mul_add,Nat.mul_one]; omega

end ATL.Complexity.SparseWork
