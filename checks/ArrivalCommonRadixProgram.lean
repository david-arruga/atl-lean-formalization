import ATL.Encoding.ArrivalCommonRadixProgram

/-! Inspect one composed run per row. Only the outer directory,
base and width are supplied by the diagnostic. -/
namespace ATL.Checks.ArrivalCommonRadixProgram
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def sample (k n : Nat) : Bare.Game where
  players := ⟨k+1,by omega⟩
  atoms := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  start := ⟨1,by decide⟩
  rows s := {
    labels := #v[n % 2 == s.val,(n / 2) % 2 == s.val]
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
  let v := [true,false,true]
  let init := PrefixRun.boot ((x.rows s).bits ++ u) x.atoms.val x.players.val b n v
  let ticks := 2*PrefixRun.steps d b n x.atoms.val
  let last := Local.after PrefixRun.prog (ticks-1) (Local.install init)
  let stop := Local.pulse PrefixRun.prog last
  let w := (RadixRow.commands x s).flatMap RadixRow.code
  let ok := !Local.stopped PrefixRun.prog last.phase && Local.stopped PrefixRun.prog stop.phase &&
    agrees stop.tapes.menu m && agrees stop.tapes.dst (w ++ v) &&
    Local.run PrefixRun.prog (ticks/2) init == PrefixRun.result m (w ++ v)
  (ok,(observe stop.tapes.dst).take w.length)

def compare (g : Bare.Game) (tail : Word) : Bool :=
  let x := Bare.attach g
  let l := List.finRange x.states.val
  let pairs := l.map fun s => row x s (Source.later x (l.drop (s.val+1)) tail)
  pairs.all Prod.fst && Source.extract (Bare.bits g ++ tail) == some (pairs.flatMap Prod.snd,tail)

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => compare (sample 0 n) []

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => compare (sample 2 n) (putHeader n [false,true])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.PrefixRun.ledger
end ATL.Checks.ArrivalCommonRadixProgram
