import ATL.Encoding.ArrivalCommonFloor

namespace ATL.Checks.ArrivalCommonEndToEnd
open Encoding Encoding.Listed Encoding.Listed.Forward Common
open Wire.Pull.Project.Expand

/-- Input, intermediate, output, first stage, second stage, stack halt, ordinary halt. -/
def clocks (g : Bare.Game) :=
  let d := Bare.table g
  (N g, (Bare.encode d).length, (Common.encode (compact g)).length,
    Gate.time (Bare.attach g), Writer.ticks d, Pipeline.time g, LinearOutput.time g)

#guard clocks (Pipeline.single 1) == (13,27,28,813,420,1234,1293)
#guard clocks (Full.exampleGame 1) == (16,37,36,1174,578,1753,1828)
#guard clocks (Full.exampleGame 3) == (26,106,69,4466,1284,5751,5892)
#guard clocks (Full.exampleGame 7) == (46,395,142,23430,3502,26933,27220)

def trial (g : Bare.Game) : Bool :=
  let D := (Bare.encode (Bare.table g)).length
  let L := (Common.encode (compact g)).length
  let T := LinearOutput.remaining g
  let W := Writer.ticks (Bare.table g)
  let B := N g ^ 2 * indexWidth (N g)
  2*D ≤ W && W ≤ 72*D && D ≤ 14*B && W ≤ 1008*B &&
    T == W+2*L+4 && (Bare.attach g).game.transitionCount * width (Bare.attach g) ≤ L && 2*D ≤ T && T ≤ 76*D && T ≤ 1064*B

#guard (List.range 8).all fun n => trial (Pipeline.single n)
#guard (List.range 4).all fun n => trial (Common.family n)
#guard (List.range 8).all fun n =>
  let g := Full.exampleGame (n+1)
  trial g && N g ^ 2 * indexWidth (N g) ≤ 128 * Writer.ticks (Bare.table g)

#print axioms ATL.Encoding.Listed.Forward.Common.output_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.Writer.stage_tight
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.tight_tail
end ATL.Checks.ArrivalCommonEndToEnd
