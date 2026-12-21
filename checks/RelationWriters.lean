import ATL.Encoding.RelationLabelWriter
import ATL.Encoding.RelationAddressWriter

namespace ATL.Checks.RelationWriters
open Encoding Encoding.Listed Relation VM Forward

def exactRun {Q : Type} [DecidableEq Q] (f : Local.Program Q) (t : Nat)
    (x y : Local.State Q) :=
  let penultimate := Local.after f (2*t-1) (Local.install x)
  let last := Local.pulse f penultimate
  Local.execute f t x == y && !Local.stopped f penultimate.phase &&
    Local.stopped f last.phase && Physical.scan last.tapes.out == y.data.out.head?

def tailBits : Word := [true,false,true,true]

def addressTest {q r : Nat} (i : Key q r) :=
  let w := false::putHeader (i.1.val*r+i.2.val) []
  let x := AddressWriter.ready .tag i tailBits
  let y := AddressWriter.ready .done i (w.reverse ++ tailBits)
  addr i == i.1.val*r+i.2.val && exactRun AddressWriter.prog (AddressWriter.time i) x y

/-- info: true -/
#guard_msgs in
#eval [1,2,3,5].all fun q => [1,2,3,5].all fun r => (pairs q r).all addressTest

def field (p m : Nat) (i : Fin p) := m.testBit i.val

def labels (p a b : Nat) :=
  let xs := List.finRange p
  let l := field p a
  let r := field p b
  let x := LabelWriter.start l r xs [true,false] [false,true] tailBits
  let y := LabelWriter.finish l r xs [true,false] [false,true] tailBits
  exactRun LabelWriter.prog (30*p+9) x y &&
    y.data.out.length == 28*p+7+tailBits.length

/-- info: true -/
#guard_msgs in
#eval (List.range 4).all fun p => (List.range (2^p)).all fun a =>
  (List.range (2^p)).all (labels p a)

end ATL.Checks.RelationWriters
