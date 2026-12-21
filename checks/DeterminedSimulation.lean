import ATL.Model.TargetDeterminacy
import ATL.Encoding.RelationDetermined

namespace ATL.Checks.DeterminedSimulation
open Encoding Encoding.Listed ATL.Encoding.Listed.Relation

def one : Block.Positive := ⟨1,by decide⟩
def two : Block.Positive := ⟨2,by decide⟩

def turn (n : Nat) (owner : Bool) : Board two one 3 where
  start := 0
  rows s := {
    labels := #v[s.val > 0 && n.testBit (s.val-1)]
    moves := fun a => if s = 0 then
      if (a.val == 1) == owner then [[1],[2]] else [[1,2]]
      else [[s]]
    positive := by intro; split <;> try split
                   all_goals simp }

def diagonal (n : Nat) : Board two one 5 where
  start := 0
  rows s := {
    labels := #v[s.val > 0 && n.testBit (s.val-1)]
    moves := fun a => if s = 0 then
      if a.val = 0 then [[1,2],[3,4]] else [[1,3],[2,4]]
      else [[s]]
    positive := by intro; split <;> try split
                   all_goals simp }

def row (a : Fin two.val) := a.val == 0

def trial (x y : Nat) (b : Bool) :=
  let X := turn x b
  let Y := diagonal y
  accepted X && accepted Y &&
    solve X Y row false == mixed X Y row (fun a => !(row a))

/-- info: true -/
#guard_msgs in
#eval (List.range 4).all fun x => (List.range 16).all fun y =>
  [false,true].all (trial x y)

/-- info: (some true, some false) -/
#guard_msgs in
#eval (solve (diagonal 9) (turn 1 true) row false,
  mixed (diagonal 9) (turn 1 true) row (fun a => !(row a)))

end ATL.Checks.DeterminedSimulation
