import ATL.Encoding.ArrivalCommonRadixLabels

/-! Compare the actual tape contents, including arbitrary continuations.
Check entry just past the labels and entry at the first row bit. -/
namespace ATL.Checks.ArrivalCommonRadixShared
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

def checkShared (g : Bare.Game) (tail continuation : Word) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s =>
    let base := Direct.base x s
    let m := Select.input x s tail
    let t := 2*Seek.steps (x.rows s).menus base x.game.copies.length
    let z := Seek.boot m x.players.val base x.game.copies.length continuation
    let last := Local.after Seek.prog (t-1) (Local.install z)
    let stop := Local.pulse Seek.prog last
    let expected := (RadixRow.shared x s).flatMap RadixRow.code ++ continuation
    let t' := 2*Labels.steps (x.rows s).menus x.atoms.val base x.game.copies.length
    let z' := Labels.boot ((x.rows s).bits ++ tail) x.atoms.val x.players.val base
      x.game.copies.length [] continuation
    let last' := Local.after Labels.prog (t'-1) (Local.install z')
    let stop' := Local.pulse Labels.prog last'
    let expected' := Source.copy (x.rows s).labels.toList ++ expected
    !Local.stopped Labels.prog last'.phase && Local.stopped Labels.prog stop'.phase &&
      agrees stop'.tapes.menu m && agrees stop'.tapes.dst expected' &&
      Local.run Labels.prog (t'/2) z' == Labels.out .done m [] expected' &&
      !Local.stopped Seek.prog last.phase && Local.stopped Seek.prog stop.phase &&
      agrees stop.tapes.menu m && agrees stop.tapes.dst expected &&
      Local.run Seek.prog (t/2) z == Seek.result m expected

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => checkShared (sample 0 n) [] [true]

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => checkShared (sample 2 n) [true,false] (putHeader n [])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Seek.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Labels.physical
end ATL.Checks.ArrivalCommonRadixShared
