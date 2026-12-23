import checks.RelationStackSplit
import ATL.Encoding.RelationStackRaw

namespace ATL.Checks.RelationStackRaw
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open RelationStackBoth

def trial (K : Nat) (w : Word) (expected : Option Reader.Logs) : Bool := Id.run do
  let a := rawStage K ()
  let mut pc := a.start
  let mut data := snapshot (rawData w)
  let limit := K+26*w.length+4
  for n in [:limit+1] do
    if let some bit := a.answer pc then return !bit && expected.isNone
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    match p with
    | .inl q => pc := q
    | .inr _ =>
      match expected with
      | none => return false
      | some l => return n < limit && data == snapshot (splitData l)
  return false

def sample (member : Bool) :=
  let z := RelationStackMenus.fork member
  let w := pair.bits z
  trial 1 w (some (Reader.stackImage z)) &&
    trial 3 w (some (Reader.stackImage z)) &&
    trial 0 w none && trial 1 (w ++ [false]) none && trial 1 (w ++ [true]) none &&
    (List.range w.length).all (fun n => trial 1 (w.take n) none)

#guard trial 0 [] none
#guard sample false
#guard sample true
#guard (List.finRange 210).all fun i => readerCode.encode (readerCode.decode i) == i

end ATL.Checks.RelationStackRaw
