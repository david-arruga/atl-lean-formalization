import ATL.Encoding.ArrivalTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalGenerate
open Encoding Encoding.Listed Encoding.Listed.Forward

def game (k : Nat) (d : Fin (k+1) → Block.Positive) : GameInput where
  players := ⟨k+1,by omega⟩
  states := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  start := 0
  rows _ := { labels := #v[true], menus := d, next := fun _ => 0 }
  formula := .atom 0

def trial (x : GameInput) : Bool :=
  let w := encodeGame x
  let t := Generate.report w
  let bad := Generate.report w.dropLast
  t.1 == Tape.report w && x.players.val^2*x.game.transitionCount ≤ t.1.2.2 && t.1.1.1.isSome && t.2.cutBits == 3*x.game.transitionCount*indexWidth x.states.val &&
    t.2.layerBits ≤ w.length^3 && t.2.layerRecords ≤ w.length^2 &&
    bad.1.1.1.isNone && bad.2 == ⟨0,0,0⟩ && (Generate.report (w ++ [true])).1.1.1.isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 81).all fun n =>
  trial (game 3 fun a => ⟨(n / 3^a.val)%3+1,by omega⟩)

/-- info: true -/
#guard_msgs in
#eval (List.range 64).all fun n =>
  let x := game n fun _ => ⟨1,by decide⟩
  let w := encodeGame x
  let t := Generate.report w
  let k := n+1
  t.1.1.2.generatedBits == k && 2*t.2.layerBits == k*(k+1) &&
    t.2.layerRecords == k+1 && t.2.cutBits == 3 && trial x

/-- info: true -/
#guard_msgs in
#eval (List.range 16).all fun n =>
  trial (Active.rotating n) && trial (Diagonal.game n)

def cuts (u : Word) : Bool :=
  (List.range 7).all fun w => (List.range 9).all fun k =>
    Generate.cut w (List.replicate k [true]) u == (u.take (k*w),u.drop (k*w))

def sweep : Nat → Word → Bool
  | 0,u => cuts u
  | n+1,u => cuts u && sweep n (true::u) && sweep n (false::u)

/-- info: true -/
#guard_msgs in
#eval sweep 6 []

/-- A single state with two actions per player but no destination
bits or query. The validator must reject before profile generation. -/
def missingTable (k : Nat) : Word :=
  putHeader k [] ++ putHeader 1 [] ++ putHeader 1 [] ++ [false,true] ++
    (List.replicate k (putHeader 2 [])).flatten

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun n =>
  let k := 2^(n+5)
  let w := missingTable k
  let r := Generate.report w
  w.length == 4*k+7 && (GameCost.scan w).2 == n+12 &&
    r.1.1.1.isNone && r.2 == ⟨0,0,0⟩

end ATL.Checks.ArrivalGenerate
