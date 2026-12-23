import ATL.Encoding.RelationStackFuel

namespace ATL.Checks.RelationStackFuel
open Complexity Encoding Listed.Relation Listed.Relation.StackSweep
open Listed.Forward

/-- Compute the first local stop directly, including fault states.
Compare both the compiled time and the previous observation. -/
def trial (w : Word) : Bool := Id.run do
  let mut s := StackSweep.boot w
  for d in [:6*w.length+2] do
    if VM.prog.final s.pc then
      let t := DoubleSweep.cost w.length (d+1)
      let b := s.data.bits.head?.getD false
      return t ≤ 64*(w.length+2)^2 && result w == b &&
        (evaluator.observe w (t-1)).isNone && evaluator.observe w t == some b
    let r := Local.step VM.prog s
    if fuel r >= fuel s then return false
    s := r
  return false

def all (n : Nat) := (List.range (2^n)).all fun x =>
  trial ((List.range n).map x.testBit)

#guard (List.range 4).all all
#guard trial [true,true,true,true]
#guard trial [true,false,true,true,true,true,false,true,true,true,true,false,false]

end ATL.Checks.RelationStackFuel
