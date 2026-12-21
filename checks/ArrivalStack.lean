import ATL.Encoding.ArrivalStackWriter
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalStack
open Encoding Encoding.Listed Encoding.Listed.Forward Stack
open Wire.Pull.Header

def localRun (n b : Nat) :=
  let d : Menus 2 := fun j => ⟨(n / 3^j.val)%3+1,by omega⟩
  let r : Slices.Part 2 1 := ⟨#v[true],d,[]⟩
  let u := b+entries d
  let cache := Tape.stream (MenuControl.items u b r)
  let input := MenuControl.input d
  let w := indexWidth u
  let m := boot input cache w [true,false]
  let t := MenuControl.duration u b r
  let word := MenuControl.push (Tape.render u (build b) r).block.out.bits [false]
  let target := terminal cache w 2 word
  (run rule (t-1) m).cpu.mode != .done && run rule t m == target &&
    execute (MenuControl.fuel input cache) m == target

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all fun n => [0,1,7,15].all (localRun n)

def trial (x : GameInput) :=
  let w := encodeGame x
  let z := Stack.write w
  z.isSome && z == Generate.write w && (Stack.write w.dropLast).isNone &&
    (Stack.write (w ++ [true])).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (words n).flatMap fun w => [true::w,false::w]

/-- Deliberately broken caches exercise the private fault branches.
These are equivalence checks, not a second external validator. -/
def compare (c : Word) (w : Nat) :=
  let s := putHeader 1 []
  let t := MenuControl.execute (MenuControl.fuel s c) (.readMenu s c w 0 0 [])
  call s c w [] == result t

/-- info: true -/
#guard_msgs in
#eval (words 6).all fun c => (List.range 4).all (compare c)

end ATL.Checks.ArrivalStack
