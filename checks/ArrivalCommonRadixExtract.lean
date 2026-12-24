import ATL.Encoding.ArrivalCommonRadixExtract

/-! Enter on one tape only. The table returns the next state cyclically.
The suffix can itself start with more valid fields. -/
namespace ATL.Checks.ArrivalCommonRadixExtract
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def game (k p q n : Nat) : Bare.Game where
  players := ⟨k+1,by omega⟩
  atoms := ⟨p+1,by omega⟩
  states := ⟨q+1,by omega⟩
  start := ⟨q,Nat.lt_succ_self q⟩
  rows s := {
    labels := Vector.ofFn fun a => (a.val+s.val+n) % 2 == 0
    menus := fun a => ⟨1 + (n / (3^a.val) + s.val) % 3,by omega⟩
    next := fun _ => ⟨(s.val+1) % (q+1),Nat.mod_lt _ (by omega)⟩
  }

def agrees (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all fun j => t.cells (t.head-Int.ofNat j) == w[j]?

def check (g : Bare.Game) (u : Word) : Bool :=
  let w := Bare.bits g ++ u
  let z := Extract.boot w
  let t := 2*Extract.steps g
  let last := Local.after Extract.prog (t-1) (Local.install z)
  let stop := Local.pulse Extract.prog last
  match Source.extract w with
  | none => false
  | some (cmd,tail) =>
    !Local.stopped Extract.prog last.phase && Local.stopped Extract.prog stop.phase &&
    tail == u && agrees stop.tapes.right tail && agrees stop.tapes.dst cmd &&
    Local.run Extract.prog (t/2) z == Extract.result g u

set_option maxHeartbeats 0 in
#guard check (game 0 0 0 0) []

set_option maxHeartbeats 0 in
#guard check (game 0 3 2 2) [false,true,true,false]

set_option maxHeartbeats 0 in
#guard [0,1,3,4,8].all fun n => check (game 1 1 1 n) (putHeader n [false])

set_option maxHeartbeats 0 in
#guard [0,4,13].all fun n => check (game 2 2 0 n) (Bare.bits (game 0 0 0 0))

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Extract.physical
end ATL.Checks.ArrivalCommonRadixExtract
