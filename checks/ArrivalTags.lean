import ATL.Encoding.ArrivalTaggedEndpoint
import ATL.Encoding.ArrivalSeparation

namespace ATL.Checks.ArrivalTags
open Encoding Encoding.Listed Encoding.Listed.Forward
open Wire.Pull.Header

def endAt (u b : Nat) :=
  let ws := List.replicate (u-b) [false]
  let r := Tags.mark u (build b) ws
  let fields := r.1.map Prod.snd
  let expected := ((List.finRange u).drop b).map fun i => putIndex i []
  fields == expected && r.2 == build u &&
    r.2.visits + ones r.2.digits == 2*u

/-- info: true -/
#guard_msgs in
#eval (List.range 66).all fun u => (List.range (u+1)).all (endAt u)

/-- info: true -/
#guard_msgs in
#eval [127,128,129,255,256,257,511,512,513,1023,1024,1025].all fun u =>
  [0,1,u/2,u-1,u].all (endAt u)

def trial (n : Nat) :=
  let w := encodeGame (Diagonal.game n)
  let r := Tags.report w
  let t := ActionBits.report w
  r.1.isSome && r.1 == t.1 && r.2.generatedBits == t.2.1 &&
    r.2.inspectedBits == t.2.2 && r.2.tagBits == (n+1)*indexWidth (n+2) &&
    r.2.carryVisits == (build (n+2)).visits &&
    Tags.report w.dropLast == (none,⟨0,0,0,0⟩)

/-- info: true -/
#guard_msgs in
#eval (List.range 32).all trial

end ATL.Checks.ArrivalTags
