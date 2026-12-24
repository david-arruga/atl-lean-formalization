import ATL.Encoding.ArrivalCommonRadixCompilerLedger

/-! Compare both clocks on the same input and the same compact output.
Print the step decomposition separately from host runtimes. -/
namespace ATL.Checks.RadixClock
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def record (g : Bare.Game) : List Nat :=
  let x := Bare.attach g
  let t := Compiler.steps g
  [g.players.val, x.game.transitionCount, N g, (encode (compact g)).length,
    Compiler.setup x, Compiler.overhead x (Driver.states x), (Driver.output x).length,
    RadixRow.total (Source.allRows x), Compiler.assemble g, t, Compiler.ledger g,
    2*t, Pipeline.time g]

def audit (g : Bare.Game) : Bool :=
  let x := Bare.attach g
  let t := Compiler.steps g
  t == Compiler.ledger g && (encode (compact g)).length ≤ t &&
    2*t ≤ 3200*DirectCost.U x && 2*t ≤ 3130*(Measure.units x)^3 &&
    2*t ≤ 3130*(N g)^3

set_option maxHeartbeats 0 in
#guard (List.range 17).all fun n =>
  audit (Pipeline.single n) && audit (Full.exampleGame n) &&
  (n+1)^3 ≤ Compiler.steps (Full.exampleGame (n+1))

set_option maxHeartbeats 0 in
#eval [0,1,3,7,15,31,63].map fun n => record (Pipeline.single n)

set_option maxHeartbeats 0 in
#eval [0,1,3,7,15,31].map fun n => record (Full.exampleGame n)

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.fixedTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.exactTime
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.separation
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.stress
end ATL.Checks.RadixClock
