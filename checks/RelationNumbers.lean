import checks.RelationInitial
import ATL.Encoding.RelationNumbers

namespace ATL.Checks.RelationNumbers
open Encoding Encoding.Listed Forward Relation VM Validation
open RelationReader (one three sample)
open RelationPhysical (matchesTape)
open RelationInitial (asymmetric)

def check {q : Nat} (xs : List (Fin q)) :=
  let n := Numeral.time xs
  let a := Numeral.next q (Numeral.binary xs) []
  let t := Local.after Numeral.prog (2*n-1) (Local.install a)
  let u := Local.pulse Numeral.prog t
  n ≤ xs.length * (6*q+4*indexWidth q+1) + 2 &&
    Local.execute Numeral.prog n a == Numeral.ready xs &&
    !Local.stopped Numeral.prog t.phase && Local.stopped Numeral.prog u.phase &&
    matchesTape (Numeral.unary xs) u.tapes.left &&
    matchesTape (Stack.unary (indexWidth q)) u.tapes.width

/-- info: true -/
#guard_msgs in
#eval (List.range 18).all fun q =>
  let xs := List.finRange q
  check xs && check xs.reverse && check (xs ++ xs.reverse)

def drive {K : Nat} : Nat → Numbers.State K → Option (Numbers.State K)
  | 0,_ => none
  | t+1,x => if Numbers.stopped x then some x else drive t (Numbers.tick x)

def sideOK (x : Source) (s : Numeral.Pair) :=
  let g := Consumer.image x
  matchesTape (putHeader g.start.val []) s.1.tapes.left &&
    matchesTape (Numeral.unary (Numeral.tape g)) s.2.tapes.left

def trial (K : Nat) (w : Word) :=
  match drive (min 200000 (Numbers.budget K w.length)+1) (Numbers.start K w),permitted K w with
  | some .reject,none => true
  | some (.convert f l r),some z =>
    sideOK (source (lhs z)) l && sideOK (source (rhs z)) r && matchesTape z.mask.toList.reverse f.mask &&
      matchesTape (Initial.bits z).reverse f.seed.tapes.out &&
      matchesTape (Streams.menus (Consumer.image (source (lhs z)))) f.lmenu &&
      matchesTape (Streams.menus (Consumer.image (source (rhs z)))) f.rmenu
  | _,_ => false

/-- info: true -/
#guard_msgs in
#eval [asymmetric,sample one one three false,sample three one one false,
       sample one one one true,RelationValidation.examplePair [2] [1,2]].all fun z =>
  let w := pair.bits z
  let k := z.left.players.val
  trial k w && trial (k-1) w && trial k (w++[false]) && trial k (w.take (w.length-1))

end ATL.Checks.RelationNumbers
