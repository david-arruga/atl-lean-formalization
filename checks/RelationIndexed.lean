import checks.RelationNumbers
import ATL.Encoding.RelationIndexed

namespace ATL.Checks.RelationIndexed
open Encoding Encoding.Listed Forward Relation VM Validation
open RelationReader (one three sample)
open RelationPhysical (matchesTape)
open RelationInitial (asymmetric)

def drive {K : Nat} : Nat → Indexed.State K → Option (Indexed.State K)
  | 0,_ => none
  | t+1,x => if Indexed.stopped x then some x else drive t (Indexed.tick x)

def sideOK {q p : Nat} (a : RelationCheck.Table q p) (m : Word) : Rows.State → Bool
  | .done mask dst out => matchesTape m mask && matchesTape [] dst &&
      matchesTape (Rows.menus a).reverse out
  | _ => false

def trial (K : Nat) (w : Word) :=
  match drive (min 250000 (Indexed.budget K w.length)+1) (Indexed.start K w),permitted K w with
  | some .reject,none => true
  | some (.join f l r),some z =>
    sideOK (Initial.left z) z.mask.toList l && sideOK (Initial.right z) z.mask.toList r &&
      matchesTape (Initial.bits z).reverse f.seed.tapes.out &&
      matchesTape (putHeader z.left.start.val []) f.left &&
      matchesTape (putHeader z.point.val []) f.right
  | _,_ => false

/-- info: true -/
#guard_msgs in
#eval [asymmetric,sample one one three false,sample three one one false,
       sample one one one true,RelationValidation.examplePair [2] [1,2]].all fun z =>
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial k (w++[false]) && trial k (w.take (w.length-1))

end ATL.Checks.RelationIndexed
