import ATL.Encoding.ArrivalRowTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalRowMachine
open Encoding Encoding.Listed Encoding.Listed.Forward RowMachine
open Wire.Pull.Header

def trial (x : GameInput) :=
  let w := encodeGame x
  let t := ticks w
  let v := Shared.write w
  let n := t+7
  v.isSome && t > 0 && t ≤ budget w.length &&
    (report (t-1) w).isNone && report t w == v.map (·,0) &&
    report n w == v.map (·,7) && write w == v &&
    (write w.dropLast).isNone && (write (w ++ [false])).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 7).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

def localCheck (n : Nat) :=
  let d : Menus 2 := fun j => ⟨(n / 3^j.val)%3+1,by omega⟩
  let r : Slices.Part 2 3 := ⟨#v[true,false,false],d,[]⟩
  let u := 8+entries d
  let c := Tags.field u (build 8)
  let o := [false,true,true]
  let m := start u r c o
  let t := time u 8 r
  let out := MenuControl.push (Tape.render u (build 8) r).block.out.bits o
  let goal := done (Ticket.finish (ActionBits.store d) c) (Stack.unary (indexWidth u)) out
  let prev := after (2*t-1) (install m)
  let last := pulse prev
  let target := install goal
  let sample := fun a => ((List.range (out.length+4)).map fun (i : Nat) =>
    map (fun (t : Physical.Tape) => t.cells (i-1 : Int)) a)
  (execute (t+5) m == (goal,5)) && !halted prev.phase && last.phase == target.phase &&
    map Physical.Tape.head last.tapes == map Physical.Tape.head target.tapes &&
    sample last.tapes == sample target.tapes

/-- info: true -/
#guard_msgs in
#eval (List.range 9).all localCheck

end ATL.Checks.ArrivalRowMachine
