import ATL.Encoding.ListedPickWitness

namespace ATL.Checks.ListedPick
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Selection

def menu : List (List (Fin 3)) := [[0],[],[2,2],[0]]

theorem boundaries :
    lookup (q := 3) [] 0 = (([],1),1) ∧
    lookup menu 0 = (([0],1),2) ∧
    lookup menu 1 = (([],2),7) ∧
    lookup menu 2 = (([2,2],3),14) ∧
    lookup menu 3 = (([0],4),18) ∧
    lookup menu 4 = (([],5),23) := by decide +kernel

theorem overrun :
    lookup (q := 3) [[1],[0]] 2 = (([],3),11) ∧
    lookup (q := 3) [] 2 = (([],1),6) := by decide +kernel

def trial (m n : Nat) :=
  let xs := (List.finRange m).map fun i => [i]
  let r := lookup xs n
  let expected := (xs[n]?).getD []
  r.1.1 == expected && r.1.2 == min m n + 1 &&
    r.1 == pick xs n && r.2 ≤ price n && price n ≤ 7*n+2 &&
    (n ≥ m || r.2 == price n)

/-- info: true -/
#guard_msgs in
#eval (List.range 66).all fun m => (List.range 130).all (trial m)

/-- info: true -/
#guard_msgs in
#eval [127,128,255,256,511,512,1023,1024].all fun n =>
  trial n n && trial (n+1) n && trial (n-1) n

end ATL.Checks.ListedPick
