import ATL.Encoding.ArrivalCommonRadixActions

/-! Compare the actual tape contents, including arbitrary continuations.
The outer traversal and literal commands here are still functional. -/
namespace ATL.Checks.ArrivalCommonRadixActions
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def sample (k n : Nat) : Bare.Game where
  players := ⟨k+1,by omega⟩
  atoms := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  start := ⟨1,by decide⟩
  rows s := {
    labels := #v[s.val == 1,s.val == 0]
    menus := fun a => ⟨1 + ((n / (3^a.val) + s.val) % 3),by omega⟩
    next := fun _ => s
  }

def agrees (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all fun j => t.cells (t.head-Int.ofNat j) == w[j]?

def trial (g : Bare.Game) (u v : Word) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s =>
    let d := (x.rows s).menus
    let b := Direct.base x s
    let n := x.game.copies.length
    let m := Select.input x s u
    (List.finRange x.players.val).all fun a =>
      let cfg := Repeat.setup a b n
      let k := (d a).val
      let r := Repeat.waiting m cfg v k
      let t := 2*(Repeat.time d a b n k+1)
      let last := Local.after Repeat.prog (t-1) (Local.install r)
      let stop := Local.pulse Repeat.prog last
      let w := Repeat.instructions d a b n k
      !Local.stopped Repeat.prog last.phase && Local.stopped Repeat.prog stop.phase &&
        agrees stop.tapes.menu m && agrees stop.tapes.pending cfg &&
        agrees stop.tapes.dst (w ++ v) &&
        Local.run Repeat.prog (t/2) r == Repeat.result m cfg (w ++ v) &&
        (k == 1 || Source.copy (putHeader k []) ++ w == (RadixRow.menu x s a).flatMap RadixRow.code)

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => trial (sample 0 n) [] [true]

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => trial (sample 2 n) [true,false] (putHeader n [])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Repeat.inline_eq
end ATL.Checks.ArrivalCommonRadixActions
