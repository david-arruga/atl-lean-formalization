import checks.RelationPhysical
import ATL.Encoding.RelationNestTest

namespace ATL.Checks.RelationNest
open Encoding Encoding.Listed Forward Relation VM
open RelationPhysical (matchesTape)

def check {q r : Nat} (xs : List (List (Fin q))) (ys : List (List (Fin r)))
    (rev : Bool) (w : Nat) (expected : Word) :=
  let a := [true,false,false]
  let b := [false,true,true]
  let o := [false,true]
  let s := Nest.writer rev
  let p := Script.program s
  let x := Script.entry s (Nest.frame xs ys w a b o)
  let n := Nest.time rev w (Nest.erase xs) (Nest.erase ys)+1
  let t := Local.after p (2*n-1) (Local.install x)
  let u := Local.pulse p t
  !Local.stopped p t.phase && Local.stopped p u.phase &&
    matchesTape (Rows.record xs ++ a) u.tapes.left &&
    matchesTape (Rows.record ys ++ b) u.tapes.right &&
    matchesTape (Gather.push expected o) u.tapes.out

def trial (xs : List (List (Fin 2))) (ys : List (List (Fin 5))) :=
  check xs ys false 5 ((VM.test Prod.mk xs ys).bits addr) &&
  check ys xs true 5 ((VM.test (fun j i => (i,j)) ys xs).bits addr)

/-- info: true -/
#guard_msgs in
#eval trial [[0,1],[1,1]] [[4,0],[1],[2,3]] && trial [] [] &&
  trial [[],[1,0]] [[2],[]] && trial [[0]] [] && trial [] [[1]]

end ATL.Checks.RelationNest
