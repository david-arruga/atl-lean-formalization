import ATL.Complexity.RegionStack

/-! Child reads address stored bit rows. Temporal operations compute
a vector before copying. The stack invariant excludes underflow on
compiled programs, even though subtraction on naturals is total. -/
namespace ATL.Complexity.RegionInstruction
open Encoding EndpointDirectory EndpointRegion RegionBank RegionStack SharedSchedule
open Instructions (Op)
open SparseEval (read)

variable {q k p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)

def arity : Op k p → Nat
  | .atom _ => 0
  | .disj | .until _ => 2
  | _ => 1

def lower (v : Mem) (o : Op k p) : Mem := {v with top := v.top-arity o}

inductive Source (q : Nat) where
  | point (f : Fin q → Bool)
  | stored (v : Vector Bool q)
  | complement (v : Vector Bool q)

def value : Source q → Fin q → Bool
  | .point f => f
  | .stored v => read v
  | .complement v => fun i => !read v i

def compute (v : Mem) : Op k p → Source q
  | .atom a => .point fun i => d.labels[i.val][a.val]
  | .neg => .point fun i => !peek v i
  | .disj => .point fun i => peek v i || peek (pop v) i
  | .next c =>
    let z := EndpointWriter.run d (read c) (fun _ => true) m u
    let r := next (peek v) m z
    .stored r
  | .always c =>
    let z := EndpointWriter.run d (read c) (fun _ => true) m u
    let r := solve true (fun i => !peek v i) m z
    .complement r
  | .until c =>
    let z := EndpointWriter.run d (read c) (peek v) m u
    let r := solve false (peek (pop v)) m z
    .stored r

def step (r : Nat) (v : Mem) (o : Op k p) : Mem :=
  push (lower v o) r (value (compute d m u v o))

variable {r : Nat} {v : Mem} {st out : Stack q}

theorem one (x : Vector Bool q) : Vector.ofFn (read x) = x := Vector.ofFn_getElem
theorem neg (x : Vector Bool q) : Vector.ofFn (fun i => !read x i) = x.map (!·) := by
  apply Vector.ext; intro i h; simp [SparseEval.read]

theorem sound (o : Op k p) (h : Holds v r st) (ok : EndpointSchedule.step d m u o st = some out) :
    arity o ≤ v.top ∧ Holds (step d m u r v o) (r+1) out := by
  have ht := height h
  have ar : arity o ≤ v.top := by
    rw [ht]
    unfold EndpointSchedule.step at ok
    split at ok <;> first | contradiction | simp [arity]
  refine ⟨ar,?_⟩
  have hp := fun (t : Mem) (l : Stack q) (e : Holds t r l) => pushed e (value (compute d m u v o))
  cases o with
  | atom a =>
    simp only [EndpointSchedule.step,Option.some.injEq] at ok
    subst out
    exact hp _ _ h
  | neg | «next» _ | always _ =>
    cases st with
    | nil => simp only [EndpointSchedule.step,reduceCtorEq] at ok
    | cons x st =>
      rw [Holds] at h
      simp only [EndpointSchedule.step,Option.some.injEq] at ok
      subst out
      have e := hp _ _ h.2.2.2
      simp only [step,compute,value,h.2.2.1,neg,one] at e ⊢
      exact e
  | disj | «until» _ =>
    cases st with
    | nil => simp only [EndpointSchedule.step,reduceCtorEq] at ok
    | cons x st =>
      cases st with
      | nil => simp only [EndpointSchedule.step,reduceCtorEq] at ok
      | cons y st =>
        rw [Holds,Holds] at h
        simp only [EndpointSchedule.step,Option.some.injEq] at ok
        subst out
        have e := hp _ _ h.2.2.2.2.2.2
        have orEq : Vector.ofFn (fun i => read x i || read y i) = Vector.zipWith Bool.or x y := by
          apply Vector.ext; intro i h; simp [SparseEval.read]
        simp only [step,compute,value,h.2.2.1,h.2.2.2.2.2.1,orEq,one] at e ⊢
        exact e

end ATL.Complexity.RegionInstruction
