import ATL.Encoding.ArrivalCommonMarkerTable
namespace ATL.Checks.ArrivalCommonMarker
open Encoding Encoding.Listed Encoding.Listed.Forward Common LinearOutput Marker

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false::w,true::w]

def trial (w : Word) : Bool :=
  let n := Marker.ticks w
  let y := Marker.run n (Marker.boot w)
  y.pc == .done && (Marker.run (n-1) (Marker.boot w)).pc != .done &&
    y.dest.head == 0 && y.source.head == 0 &&
    (List.range (w.length+2)).all fun i =>
      let j : Int := (i : Int)-1
      y.dest.cells j == content w j && y.source.cells j == none

def integrated (g : Bare.Game) : Bool :=
  let n := Marker.time g
  let x := Marker.start (Bare.bits g)
  let y := Marker.after (n-1) x
  let z := Marker.tick y
  let w := Common.encode (compact g)
  n + 3 == LinearOutput.time g && y.phase != some .done && z.phase == some .done &&
    z.tape.head == 0 && (List.range (w.length+2)).all fun i =>
      let j : Int := (i : Int)-1
      z.tape.cells j == content w j

set_option maxHeartbeats 0 in
#guard (List.range 13).all fun n => (words n).all trial

set_option maxHeartbeats 0 in
#guard (List.range 4).all fun n => integrated (Pipeline.single n) && integrated (Common.family n)

#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.comparison
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.finite_control
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.tape_obstruction
end ATL.Checks.ArrivalCommonMarker
