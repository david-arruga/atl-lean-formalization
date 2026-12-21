import ATL.Encoding.ArrivalStackUnique

namespace ATL.Checks.ArrivalPhysical
open Encoding Encoding.Listed Encoding.Listed.Forward Stack Physical

def sameTape (n : Nat) (x y : Tape) :=
  x.head == y.head && (List.range (n+3)).all fun i =>
    x.cells (Int.ofNat i-1) == y.cells (Int.ofNat i-1)

def trial (s : Word) (op : Op) :=
  let a := place s
  let b := move a (beginOp op (scan a))
  let c := move b (endOp op (scan b))
  sameTape (s.length+2) c (place (update op s))

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (words n).flatMap fun w => [true::w,false::w]

/-- info: true -/
#guard_msgs in
#eval (words 7).all fun s => [Op.keep,.pop,.push true,.push false].all (trial s)

/-- Check completion and cells around the boundary for every tape. -/
def rowTrial (n b : Nat) :=
  let d : Menus 1 := fun _ => ⟨n+1,by omega⟩
  let r : Slices.Part 1 1 := ⟨#v[false],d,[]⟩
  let u := b+entries d
  let c := Tape.stream (MenuControl.items u b r)
  let w := indexWidth u
  let m := install (boot (MenuControl.input d) c w [false,true])
  let t := 2*MenuControl.duration u b r
  let o := MenuControl.push (Tape.render u (Wire.Pull.Header.build b) r).block.out.bits [true]
  let z := install (terminal c w 1 o)
  let prior := after (t-1) m
  let final := pulse prior
  let eq := zipBank (sameTape (c.length+o.length+4)) final.tapes z.tapes
  !halted prior.phase && halted final.phase && final.phase == z.phase && eq == uniform true

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun n => [0,1,3,7].all (rowTrial n)

end ATL.Checks.ArrivalPhysical
