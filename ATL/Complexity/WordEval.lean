import ATL.Complexity.WordNext

/-! The shared evaluator using the bounded index and worklist programs.
Only stored tables and word indices enter the executable recursion. -/
namespace ATL.Complexity.WordEval
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SparseEval (read)

variable (d : Table q p)

def eval : InputFormula k p → Vector Bool q
  | .atom a => Vector.ofFn fun i => d.labels[i.val][a.val]
  | .neg f => (eval f).map (!·)
  | .disj f g => Vector.zipWith Bool.or (eval f) (eval g)
  | .next m f =>
    let child := eval f
    let z := SharedArena.emit d (read m) (fun _ => true)
    WordNext.region (read child) z
  | .always m f =>
    let child := eval f
    let z := SharedArena.emit d (read m) (fun _ => true)
    (WordRegion.region true (fun i => !read child i) z).map (!·)
  | .until m f g =>
    let guard := eval f
    let goal := eval g
    let z := SharedArena.emit d (read m) (read guard)
    WordRegion.region false (read goal) z

theorem refinement (r : SharedGraph.Ready k q p) (f : InputFormula k p) :
    eval r.data f = SharedEval.eval r f := by
  induction f with
  | atom a => rfl
  | neg f ih => rw [eval,ih,SharedEval.eval]
  | disj f g ih jh => rw [eval,ih,jh,SharedEval.eval]
  | next m f ih =>
    rw [eval,ih,SharedEval.eval]
    exact WordNext.agree _ _ (r.valid _ _)
  | always m f ih =>
    rw [eval,ih,SharedEval.eval]
    exact congrArg (Vector.map (!·)) (WordRegion.agree _ _ _ (r.valid _ _))
  | «until» m f g ih jh =>
    rw [eval,ih,jh,SharedEval.eval]
    exact WordRegion.agree _ _ _ (r.valid _ _)

def run (u : Dense k q p) (f : InputFormula k p) := eval (prepare u) f

local notation "Tree" => InputFormula x.players.val x.atoms.val
theorem agree (f : Tree) : run (dense x) f = (RegionEval.eval x f).bits := by
  exact (refinement (SharedGraph.ready x) f).trans
    ((SharedEval.agree x f).trans (SparseEval.agree x f))

theorem semantic (f : Tree) (s : Fin Q) :
    (run (dense x) f)[s.val] = true ↔ x.game.toModel.Satisfies f.decode s := by
  rw [agree]
  exact RegionEval.semantic x f s

end ATL.Complexity.WordEval
