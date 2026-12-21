import checks.RelationPhysical
import ATL.Encoding.RelationFramedRead

namespace ATL.Checks.RelationFramed
open Encoding Encoding.Listed Forward Relation VM Script
open RelationPhysical (matchesTape)

def check (q r : Nat) (rev : Bool) :=
  (List.finRange q).all fun i => (List.finRange r).all fun j =>
    let x := if rev then j.val else i.val
    let y := if rev then i.val else j.val
    let l := putHeader x [true,true,false]
    let h := putHeader y [false,true,false]
    let o := [false,true]
    let s := Framed.lookup rev
    let a := entry s (Framed.ready {} l h r o)
    let n := Framed.ticks rev r x y+1
    let u := Local.after (program s) (2*n-1) (Local.install a)
    let v := Local.pulse (program s) u
    let expected := Gather.push ((Expr.read (i,j)).bits addr) o
    !Local.stopped (program s) u.phase && Local.stopped (program s) v.phase &&
      matchesTape l v.tapes.left && matchesTape h v.tapes.right && matchesTape expected v.tapes.out

/-- info: true -/
#guard_msgs in
#eval [false,true].all fun b => check 2 5 b && check 4 3 b && check 1 1 b

end ATL.Checks.RelationFramed
