import ATL.Encoding.ListedSetEndpoint
import ATL.Encoding.ListedSetRepetition

namespace ATL.Checks.ListedSets
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Sets

theorem reordered :
    moves (q := 3) [[2,0],[1],[0,2,2]] = [[1],[0,2]] ∧
    mass (moves (q := 3) [[2,0],[1],[0,2,2]]) = 3 := by decide +kernel

theorem two_kinds :
    modelBits (Repetition.exampleGame 0 5) = 19 ∧
    modelBits (Repetition.exampleGame 5 0) = 29 ∧
    modelBits (normalize (Repetition.exampleGame 5 5)) = 9 := by decide +kernel

abbrev Choice := List (Fin 2)
def options : List Choice := [[],[0],[1],[0,0],[0,1],[1,0],[1,1]]

def sample (a b c d : Choice) : Source where
  players := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows s := {
    labels := #v[decide (s = 0)]
    moves := fun i => if i = 0 then [a,b] else [c,d]
    positive := by intro i; split <;> simp }
  formula := .next #v[true,false] (.atom 0)

def card (a : Choice) := (a.contains 0).toNat + (a.contains 1).toNat

def pair (a b : Choice) :=
  if a.contains 0 == b.contains 0 && a.contains 1 == b.contains 1 then card a
  else card a + card b

def trial (a b c d : Choice) :=
  let x := sample a b c d
  let y := normalize x
  let z := normalize y
  let w := encode y
  let ans := decideWord w
  size x == 2 + 2*(pair a b + pair c d) && size x == size y &&
    y.memberships == cardinalities x && w == encode z &&
    w.length == modelBits y + labels y + query y &&
    ans == decideWord (encode x) &&
    (ans.isNone || modelBits y ≤ size x * (5+indexWidth 2))

/-- info: true -/
#guard_msgs in
#eval options.all fun a => options.all fun b =>
  options.all fun c => options.all (trial a b c)

/-- info: true -/
#guard_msgs in
#eval (List.range 17).all fun m => (List.range 17).all fun n =>
  let x := Repetition.exampleGame m n
  size x == 2 && modelBits x == 5 + 2*(m+1) + (m+1)*(n+1)*2 &&
    modelBits (normalize x) == 9 && x.target.game.transitionCount == m+1

end ATL.Checks.ListedSets
