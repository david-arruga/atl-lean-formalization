import ATL.Encoding.SerialSize
import ATL.Encoding.RelationSeparation

namespace ATL.Checks.SerialComparison
open Encoding Encoding.Listed Serial ATL.Encoding.Listed.Relation

def graph (xs : List (Fin 3)) : Graph one 3 where
  start := 0
  labels s := #v[s.val == 2]
  next s := if s = 0 then 1::xs else [s]
  serial _ := by split <;> simp

def trial (xs ys : List (Fin 3)) (back : Bool) :=
  let X := graph xs
  let Y := graph ys
  let a := pair.bits (instanceOf X Y)
  let want := (!(xs.contains 2) || ys.contains 2) && (!back || !(ys.contains 2) || xs.contains 2)
  (limited 1 a back).1 == some want &&
    a.length == (input X Y).length + 3 + 2*(Serial.count X + Serial.count Y)

def casesList : List (List (Fin 3)) := [[],[1],[1,1],[2],[1,2],[2,1],[2,2]]

/-- info: true -/
#guard_msgs in
#eval casesList.all fun x => casesList.all fun y => [true,false].all (trial x y)

def stressTest (n : Nat) (m back : Bool) :=
  let z := stress n (Vector.replicate _ m)
  let w := pair.bits z
  w.length == 46*n + 37 &&
    (meter w back).1 == some true && (limited n w back).1 == none &&
    probes (lhs z) (rhs z) (selected z) back ==
      4*RelationCheck.directions back*(2^(n+1)*2^(n+1))

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun n => [true,false].all fun m => [true,false].all (stressTest n m)

end ATL.Checks.SerialComparison
