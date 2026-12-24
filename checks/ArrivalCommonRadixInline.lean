import ATL.Encoding.ArrivalCommonRadixMenus
import ATL.Encoding.ArrivalCommonRadixLabels

/-! Compare the actual tape contents, including arbitrary continuations.
The row traversal, stage handoff and configuration loading remain functional. -/
namespace ATL.Checks.ArrivalCommonRadixInline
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

def observe (t : Physical.Tape) : Word :=
  (List.range t.head.toNat).map fun i => (t.cells (t.head-Int.ofNat i)).getD false

def agrees (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all fun j => t.cells (t.head-Int.ofNat j) == w[j]?

def row (x : GameInput) (s : State x) (u : Word) : Bool × Word :=
  let b := Direct.base x s
  let n := x.game.copies.length
  let d := (x.rows s).menus
  let m := Select.input x s u
  let cfg := (⟨x.players.val-1,by have := x.players.property; omega⟩ : Player x)
  let init := MenusRun.boot m cfg b n []
  let ticks := 2*(MenusRun.cost d b n x.players.val + 1)
  let last := Local.after MenusRun.prog (ticks-1) (Local.install init)
  let stop := Local.pulse MenusRun.prog last
  let w := ((List.finRange x.players.val).flatMap (RadixRow.menu x s)).flatMap RadixRow.code
  let z := (!Local.stopped MenusRun.prog last.phase && Local.stopped MenusRun.prog stop.phase &&
    agrees stop.tapes.menu m && agrees stop.tapes.dst w, observe stop.tapes.dst)
  let init := Labels.boot ((x.rows s).bits ++ u) x.atoms.val x.players.val b n [] z.2
  let t := 2*Labels.steps d x.atoms.val b n
  let out := (Local.after Labels.prog t (Local.install init)).tapes.dst
  (z.1 && agrees out ((RadixRow.commands x s).flatMap RadixRow.code),observe out)

def compare (g : Bare.Game) (tail : Word) : Bool :=
  let x := Bare.attach g
  let l := List.finRange x.states.val
  let pairs := l.map fun s => row x s (Source.later x (l.drop (s.val+1)) tail)
  pairs.all Prod.fst && Source.extract (Bare.bits g ++ tail) == some (pairs.flatMap Prod.snd,tail)

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => compare (sample 0 n) []

set_option maxHeartbeats 0 in
#guard [0,1,4,13,26].all fun n => compare (sample 2 n) (putHeader n [false,true])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.MenusRun.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Inline.physical
end ATL.Checks.ArrivalCommonRadixInline
