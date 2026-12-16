import ATL.Complexity.DirectoryScan
import ATL.Encoding.Instructions

/-! Child-before-parent code with one cons per occurrence and no
subtree appends. A stack cell holds a region. Execution never calls
the recursive evaluator on a child. -/
namespace ATL.Complexity.SharedSchedule
open Encoding
variable {k q p : Nat}
open SharedTable
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "K" => x.players.val

open Encoding.Instructions (Op code code_length)
open SparseEval (read)

def emit : InputFormula k p → List (Op k p) → List (Op k p)
  | .atom a, z => .atom a :: z
  | .neg f, z => emit f (.neg :: z)
  | .disj f g, z => emit g (emit f (.disj :: z))
  | .next c f, z => emit f (.next c :: z)
  | .always c f, z => emit f (.always c :: z)
  | .until c f g, z => emit g (emit f (.until c :: z))

theorem order (f : InputFormula k p) (z : List (Op k p)) :
    emit f z = (code f).reverse ++ z := by
  induction f generalizing z <;> simp [emit,code, *]

theorem length (f : InputFormula k p) : (emit f []).length = f.decode.nodeCount := by
  rw [order,List.append_nil,List.length_reverse,code_length]

abbrev Stack (q : Nat) := List (Vector Bool q)
variable (d : Table q p)

def step : Op k p → Stack q → Option (Stack q)
  | .atom a, st => some ((Vector.ofFn fun i => d.labels[i.val][a.val]) :: st)
  | .neg, r :: st => some (r.map (!·) :: st)
  | .disj, r :: t :: st => some (Vector.zipWith Bool.or r t :: st)
  | .next m, r :: st => some (WordNext.region (read r)
      (SharedArena.emit d (read m) (fun _ => true)) :: st)
  | .always m, r :: st => some ((WordRegion.region true (fun i => !read r i)
      (SharedArena.emit d (read m) (fun _ => true))).map (!·) :: st)
  | .until m, r :: t :: st => some (WordRegion.region false (read t)
      (SharedArena.emit d (read m) (read r)) :: st)
  | _, _ => none

def run : List (Op k p) → Stack q → Option (Stack q)
  | [], st => some st
  | op :: ops, st => (step d op st).bind (run ops)

theorem compiled (f : InputFormula k p) (z : List (Op k p)) (st : Stack q) :
    run d (emit f z) st = run d z (WordEval.eval d f :: st) := by
  induction f generalizing z st <;> simp [emit, *,run,step,WordEval.eval]

theorem prefix_safe (f : InputFormula k p) (u v : List (Op k p)) (e : emit f [] = u ++ v) :
    ∃ st, run d u [] = some st ∧ st.length ≤ u.length ∧
      run d v st = some [WordEval.eval d f] := by
  have go (l : List (Op k p)) (s : Stack q)
      (h : run d (l ++ v) s = some [WordEval.eval d f]) :
      ∃ st, run d l s = some st ∧ st.length ≤ s.length+l.length ∧
        run d v st = some [WordEval.eval d f] := by
    induction l generalizing s with
    | nil => exact ⟨_,rfl,by simp,h⟩
    | cons o l ih =>
      rw [List.cons_append,run,Option.bind_eq_some_iff] at h
      obtain ⟨m,a,b⟩ := h
      have g : m.length ≤ s.length+1 := by unfold step at a; split at a <;> cases a <;> simp
      obtain ⟨st,c,h',v'⟩ := ih m b
      exact ⟨st,by rw [run,a]; exact c,by rw [List.length_cons]; omega,v'⟩
  simpa only [List.length_nil,Nat.zero_add] using go u [] (by rw [← e,compiled]; rfl)

def execute (u : Dense k q p) (f : InputFormula k p) :=
  run (DirectoryScan.compile u) (emit f []) []

theorem agreement (f : InputFormula K x.atoms.val) :
    execute (dense x) f = some [(RegionEval.eval x f).bits] := by
  rw [execute,compiled,DirectoryScan.eq,← WordEval.agree]
  rfl

end ATL.Complexity.SharedSchedule
