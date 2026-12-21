import checks.RelationValidation
import ATL.Encoding.RelationPrepareSpec

namespace ATL.Checks.RelationPrepare
open Encoding Encoding.Listed Forward Relation VM Validation
open RelationReader (one three sample)
open RelationPhysical (matchesTape)
open RelationValidation (examplePair)

def drive {K : Nat} : Nat → Prepare.State K → Option (Prepare.State K)
  | 0,_ => none
  | t+1,x => if Prepare.stopped x then some x else drive t (Prepare.tick x)

def testSide (z : Source) (s : Local.System Unpack.PC) :=
  let x := Consumer.image z
  Local.stopped Unpack.prog s.phase &&
    matchesTape (Streams.labels x) s.tapes.action &&
    matchesTape (Streams.menus x) s.tapes.usedAction &&
    matchesTape (Streams.destinations x) s.tapes.hits &&
    matchesTape (putIndex x.start []) s.tapes.spent

def trial (K : Nat) (w : Word) :=
  match drive (min 200000 (Prepare.budget K w.length)+1) (.check (start K w)),permitted K w with
  | some .reject,none => true
  | some (.both l r m),some z =>
    testSide (source (lhs z)) l && testSide (source (rhs z)) r && matchesTape z.mask.toList.reverse m
  | _,_ => false

/-- info: true -/
#guard_msgs in
#eval [sample one three one false,sample one one three false,sample three one one false,
       examplePair [2] [2],examplePair [2] [],examplePair [2] [1,2],sample one one one true].all fun z =>
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial k (w++[false]) && trial k (w.take (w.length-1))

/-- info: (true, true, true) -/
#guard_msgs in
#eval let faster := fun (z : Instance) =>
        decide (Unpack.time (Consumer.image (source (lhs z))) < Unpack.time (Consumer.image (source (rhs z))))
      (faster (sample one one three false),!faster (sample one three one false),trial 0 [])

end ATL.Checks.RelationPrepare
