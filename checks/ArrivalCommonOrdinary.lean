import ATL.Encoding.ArrivalCommonOrdinary

namespace ATL.Checks.ArrivalCommonOrdinary
open Encoding Encoding.Listed Encoding.Listed.Forward Common.LinearOutput

def aligned (t : Physical.Tape) (x : Word) : Bool :=
  t.head == 0 && t.cells (-1) == none &&
    (List.range (x.length + 2)).all fun i => t.cells i == x[i]?

def turnTrial (w : Word) : Bool :=
  let z := run (cost w - 1) (begin w)
  z.pc == .rewind && (step z).pc == .done && aligned (step z).dest w

def trial (g : Bare.Game) : Bool :=
  let x := start (Bare.bits g)
  let t := time g
  let z := after (t-1) x
  z.phase == some .rewind && (tick z).phase == some .done &&
    aligned (tick z).tape (Common.encode (Common.compact g)) &&
    t ≤ 1379 * (Bare.bits g).length ^ 3

#guard (List.range 9).all fun n => (List.range (2^n)).all fun v =>
  turnTrial ((List.range n).map fun i => v.testBit i)

#guard [0,1,3].all fun n => trial (Common.Pipeline.single n)
#guard [0,1,2].all fun n => trial (Common.family n)

#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.physical
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.cubic
end ATL.Checks.ArrivalCommonOrdinary
