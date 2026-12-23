import checks.RelationStackRound
import checks.RelationStackMenus
import ATL.Encoding.RelationStackNumbers

namespace ATL.Checks.RelationStackBoth
open Encoding Listed Listed.Relation Listed.Relation.StackSweep
open Forward VM RelationCheck

abbrev Snapshot := RelationStackMenus.Snapshot × RelationStackRound.Snapshot

def snapshot (s : Data PairLane) : Snapshot :=
  (RelationStackMenus.snapshot (fun i => s (.inl i)),
   RelationStackRound.snapshot (fun j => s (.inr j)))

def readBank (v : Snapshot) : Data PairLane :=
  Sum.elim (RelationStackMenus.readBank v.1) (RelationStackRound.readBank v.2)

example (s : Data PairLane) : readBank (snapshot s) = s := by
  funext k
  rcases k with ((i|j)|t)|(u|v) <;>
    simp [readBank,snapshot,RelationStackMenus.readBank,RelationStackMenus.snapshot,
      RelationStackRound.readBank,RelationStackRound.snapshot]

def execute {Q : Type} (a : Stage Q Unit PairLane) (s e : Data PairLane) (last : Nat) :
    Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot s
  for n in [:last] do
    if (a.answer pc).isSome then return false
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    match p with
    | .inl q => pc := q
    | .inr _ => return n+1 == last && data == snapshot e
  return false

def trial (member : Bool) :=
  let z := RelationStackMenus.fork member
  let s := (Seed.result (Initial.left z) (Initial.right z) []).data
  let a := boardsData s (putHeader z.left.start.val []) (putHeader z.point.val [])
    (lhs z) (rhs z) (Relation.selected z)
  execute (bothStage ()) a (joinData (indexedData z) emptyData)
    (bothSteps (lhs z) (rhs z) (Relation.selected z))

#guard trial false
#guard trial true
#guard batchCode.1 == 64
#guard bothCode.1 == 130
#guard (List.finRange bothCode.1).all fun i => bothCode.2.encode (bothCode.2.decode i) == i

def answerAt {Q : Type} (a : Controller Q PairLane) (s : Data PairLane)
    (last : Nat) (expected : Bool) : Bool := Id.run do
  let mut pc := a.start
  let mut data := snapshot s
  for _ in [:last] do
    if (a.answer pc).isSome then return false
    let x := readBank data
    let (p,b) := a.rule pc (column x 0)
    data := snapshot (StackSweep.apply b x)
    pc := p
  return a.answer pc == some expected

def fromUnary (member back : Bool) :=
  let z := RelationStackMenus.fork member
  let t := groupingSteps z + indexSteps z back
  let T := numbersSuffix 1 back
  t ≤ T.budget (pair.bits z).length &&
    answerAt T.device (numbersData z) t (member && !back)

#guard groupingCode.1 == 134
#guard (List.finRange 43).all fun i => pairCode.encode (pairCode.decode i) == i
#guard fromUnary false false
#guard fromUnary true false
#guard fromUnary true true
#guard fromUnary false true

end ATL.Checks.RelationStackBoth
