import ATL.Complexity.SharedGraph

/-! All subformulas receive the same prepared table. A temporal guard
changes how successors are read and never changes the table. -/
namespace ATL.Complexity.SharedEval
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open SharedGraph
open SparseEval (read)

variable (d : Ready k q p) (c : Vector Bool k)
def step (v : Vector Bool q) :=
  SharedGraph.next (read v) _ (d.valid (read c) (fun _ => true))

def safe (v : Vector Bool q) :=
  (solve true (fun i => !read v i) _ (d.valid (read c) (fun _ => true))).map (!·)

def reach (u v : Vector Bool q) :=
  solve false (read v) _ (d.valid (read c) (read u))

def eval : InputFormula k p → Vector Bool q
  | .atom a => Vector.ofFn fun i => d.data.labels[i.val][a.val]
  | .neg f => (eval f).map (!·)
  | .disj f g => Vector.zipWith Bool.or (eval f) (eval g)
  | .next m f => step d m (eval f)
  | .always m f => safe d m (eval f)
  | .until m f g => reach d m (eval f) (eval g)

local notation "Tree" => InputFormula x.players.val x.atoms.val
theorem agree (f : Tree) : eval (ready x) f = SparseEval.eval x f := by
  induction f with
  | atom a =>
    apply Vector.ext
    intro i h
    simp [eval,SparseEval.eval,ready,SharedTable.labels]
  | neg f ih => rw [eval,ih,SparseEval.eval]
  | disj f g ih jh => rw [eval,ih,jh,SparseEval.eval]
  | next m f ih =>
    rw [eval,ih,SparseEval.eval,step]
    simp only [ready,SharedArena.plain]
    exact next_eq _ _ _
  | always m f ih =>
    rw [eval,ih,SparseEval.eval,safe]
    simp only [ready,SharedArena.plain]
    rfl
  | «until» m f g ih jh =>
    rw [eval,ih,jh,SparseEval.eval,reach]
    simp only [ready,SharedArena.stopped]
    rfl

theorem semantic (f : Tree) (s : Fin Q) : (eval (ready x) f)[s.val] = true ↔
    x.game.toModel.Satisfies f.decode s := by
  rw [agree,SparseEval.semantic]

end ATL.Complexity.SharedEval
