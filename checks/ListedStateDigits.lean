import ATL.Encoding.ListedStateBudget

namespace ATL.Checks.ListedStateDigits
open Encoding Encoding.Listed StateDigits

theorem singleton :
    intersection [[(0 : Fin 1),0,0],[0]] = ((some 0,11),6) := by decide +kernel

theorem empty_proposal :
    intersection [[(0 : Fin 1)],[]] = ((none,8),3) := by decide +kernel

theorem no_proposals :
    intersection (q := 3) [] = ((none,7),0) := by decide +kernel

theorem boundaries :
    compareState (0 : Fin 5) 4 = (false,7) ∧
    compareState (0 : Fin 5) 1 = (false,9) ∧
    compareState (4 : Fin 5) 4 = (true,9) := by decide +kernel

theorem repeated :
    search (2 : Fin 3) [2,2,2] = ((true,4),6) ∧
    search (2 : Fin 3) [2,2,0] = ((true,4),11) := by decide +kernel

def pairs (q : Nat) :=
  (List.finRange q).all fun u => (List.finRange q).all fun t =>
    let r := compareState u t
    r.1 == decide (u = t) && r.2 ≤ 3*indexWidth q &&
    r.2 > 2*indexWidth q

/-- info: true -/
#guard_msgs in
#eval (List.range 66).all pairs

def proposals : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n+1 => [] :: (List.finRange 3).flatMap fun t =>
      (proposals n).map (t :: ·)

def agree (xs : List (List (Fin 3))) :=
  let r := intersection xs
  let ys := (List.finRange 3).filter fun t => xs.all fun x => x.contains t
  r.1 == resolve xs && r.1.1 == unique ys && r.2 ≤ 3 * mass xs * 6

/-- info: true -/
#guard_msgs in
#eval (proposals 4).all fun x => (proposals 4).all fun y => agree [x,y]

end ATL.Checks.ListedStateDigits
