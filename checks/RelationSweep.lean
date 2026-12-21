import checks.RelationPhysical
import ATL.Encoding.RelationSweepCost

namespace ATL.Checks.RelationSweep
open Encoding Encoding.Listed Forward Relation VM RelationCheck
open RelationPhysical (matchesTape)

def left : Table 2 1 := ⟨#v[#v[true],#v[false]],#v[[[0,1],[1]],[[1,1]]]⟩
def right : Table 3 1 :=
  ⟨#v[#v[false],#v[true],#v[true]],#v[[[2,0]],[[1],[0,2]],[[0]]]⟩

def check {q r p : Nat} (X : Table q p) (Y : Table r p) (back : Bool) :=
  let o := [true,false,true]
  let a := Sweep.start back X Y o
  let n := Sweep.time back X Y
  let t := (Sweep.machine back).run (n-1) a
  let u := Sweep.tick t
  n ≤ Sweep.budget 3 && !Sweep.stopped t && Sweep.stopped u &&
    match u with
    | .close x y w s => matchesTape (Rows.menus X) x.rows && matchesTape (Rows.menus Y) y.rows &&
      matchesTape [] x.log && matchesTape [] y.log &&
      matchesTape [false] x.index && matchesTape [false] y.index &&
      matchesTape (AddressWriter.ones r) w &&
      matchesTape (Gather.push (cycleBits X Y back) o) s.tapes.out
    | _ => false

/-- info: true -/
#guard_msgs in
#eval [false,true].all fun b => check left right b && check right left b

end ATL.Checks.RelationSweep
