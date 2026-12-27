import ATL.Complexity.ATSPrintSizesRuns

namespace ATL.Complexity.ATSPrintSizes.Tests
open ATSStack

-- Inspect the physical stacks both at the stated time and one tick before.
private def check (seq : Bool) (m n p : Nat) : Bool :=
  let P := program seq
  let x := entry seq m n p
  let t := if seq then (9*n+4)*p+3 else 9*n+5
  let k := if seq then m+p+1 else m+1
  let N := if seq then (8*n+3)*p else 8*n+1
  let y := P.runFrom x t
  P.answer (P.runFrom x (t-1)).control == none &&
    P.answer y.control == some true &&
    y.stacks .width == List.replicate k true &&
    y.stacks .pred == List.replicate (k-1) true &&
    y.stacks .count == List.replicate N true &&
    y.stacks .clauses == List.replicate n true &&
    y.stacks .rounds == [] && y.stacks .aux == [] &&
    y.stacks .one == [true] && y.stacks .two == [true,true]

#guard check false 0 0 0
#guard check false 0 1 1
#guard check false 0 2 4
#guard check false 1 3 0
#guard check false 2 0 17
#guard check false 11 23 5
#guard check true 0 0 0
#guard check true 0 1 0
#guard check true 1 0 1
#guard check true 0 0 5
#guard check true 2 3 4
#guard check true 7 11 3

example (m n p : Nat) :
    (program false).Path (entry false m n p) (9*n+5)
      (ready .done m n 0 0 (8*n+1)) :=
  bounded m n p

example (m n p : Nat) :
    (program true).Path (entry true m n p) ((9*n+4)*p+3)
      (ready .done (m+p) n 0 0 ((8*n+3)*p)) :=
  sequential m n p

end ATL.Complexity.ATSPrintSizes.Tests
