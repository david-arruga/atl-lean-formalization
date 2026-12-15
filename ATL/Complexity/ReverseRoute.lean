import ATL.Complexity.RemainingMarks

/-! A trace of successive strict predecessors, including the final
unsuccessful search. The widths telescope, so navigation is linear. -/
namespace ATL.Complexity.ReverseRoute
open Encoding Instructions ProgramIndex RemainingMarks DecisionLink DecisionSeq

abbrev prev := PreviousMark.machine
abbrev walk := DecisionCycle.loop (stop 21 true) prev

inductive Trace (s : Tape 21) : Nat → List Nat → Nat → Prop
  | endAt {i : Nat} (last : Call prev i s (i+4) false (-3) s) : Trace s i [] (i+4)
  | visit {i j t : Nat} {js : List Nat} (lt : j < i)
      (hit : Call prev i s (i-j+1) true j s) (tail : Trace s j js t) :
      Trace s i (j :: js) (i-j+1+t)

variable {s : Tape 21} {i t : Nat} {js : List Nat}

theorem trace (h : Pending s i js) : Trace s i js (i+4+js.length) := by
  induction js generalizing i with
  | nil => exact .endAt (done h)
  | cons j js ih =>
    obtain ⟨hit,next,lt⟩ := RemainingMarks.step h
    rw [List.length_cons,show i+4+(js.length+1) = i-j+1+(j+4+js.length) by omega]
    exact .visit lt hit (ih next)

theorem realize (h : Trace s i js t) :
    Call walk i s (t+2*js.length+1) true (-3) s := by
  induction h with
  | @endAt i last =>
    simpa [Nat.add_comm] using DecisionCycle.done (stopped i s true) last
  | @visit i j t js _ hit _ ih =>
    rw [List.length_cons,show i-j+1+t+2*(js.length+1)+1 =
        0+1+(i-j+1)+1+(t+2*js.length+1) by omega]
    exact DecisionCycle.again (stopped i s true) hit ih

theorem size (x : GameInput) : (startsAt x).reverse.length = x.formula.decode.nodeCount := by
  have e := congrArg List.length (loaded x).1
  simpa [code_length] using e

theorem program (x : GameInput) :
    let n := (encodeGame x).length
    let l := x.formula.decode.nodeCount
    Trace (result x) n (startsAt x).reverse (n+4+l) ∧
    Call walk n (result x) (n+5+3*l) true (-3) (result x) := by
  have h := trace (RemainingMarks.initial x)
  have w := realize h
  rw [size] at h w
  refine ⟨h,?_⟩
  rw [show ∀ n l : Nat, n+5+3*l = n+4+l+2*l+1 by intros; omega]
  exact w

end ATL.Complexity.ReverseRoute
