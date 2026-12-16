import ATL.Complexity.EndpointRegion

/-! Run the child-before-parent program with the direct writer at
every temporal instruction. The game table is packed once. -/
namespace ATL.Complexity.EndpointSchedule
open Encoding EndpointDirectory EndpointRegion SharedTable SharedSchedule Instructions
open SparseEval (read)

variable {k q p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)

def step : Op k p → Stack q → Option (Stack q)
  | .atom a, st => some ((Vector.ofFn fun i => d.labels[i.val][a.val]) :: st)
  | .neg, r :: st => some ((r.map (!·)) :: st)
  | .disj, r :: t :: st => some (Vector.zipWith Bool.or r t :: st)
  | .next c, r :: st =>
    let z := EndpointWriter.run d (read c) (fun _ => true) m u
    some (next (read r) m z :: st)
  | .always c, r :: st =>
    let z := EndpointWriter.run d (read c) (fun _ => true) m u
    some ((solve true (fun i => !read r i) m z).map (!·) :: st)
  | .until c, r :: t :: st =>
    let z := EndpointWriter.run d (read c) (read r) m u
    some (solve false (read t) m z :: st)
  | _, _ => none

def run : List (Op k p) → Stack q → Option (Stack q)
  | [], st => some st
  | o :: os, st => (step d m u o st).bind (run os)

def execute (v : Dense k q p) (f : InputFormula k p) :=
  run (pack (DirectoryScan.compile v)) m u (SharedSchedule.emit f []) []

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val
local notation "M" => x.game.transitionCount
local notation "D" => spec x
local notation "I" => Op x.players.val x.atoms.val

theorem instruction (o : I) (st : Stack Q) :
    step (pack D) M u o st = SharedSchedule.step D o st := by
  cases o <;> cases st with
  | nil => rfl
  | cons r st =>
    cases st <;> simp only [step,SharedSchedule.step,next_eq,solve_eq] <;> rfl

theorem program (os : List (I)) (st : Stack Q) :
    run (pack D) M u os st = SharedSchedule.run D os st := by
  induction os generalizing st with
  | nil => rfl
  | cons o os ih =>
    rw [run,instruction,SharedSchedule.run,funext ih]

theorem agreement (f : InputFormula K x.atoms.val) :
    execute M u (dense x) f = some [SparseEval.eval x f] := by
  rw [execute,DirectoryScan.eq,program,SparseEval.agree]
  have h := SharedSchedule.agreement x f
  rwa [SharedSchedule.execute,DirectoryScan.eq] at h

end ATL.Complexity.EndpointSchedule
