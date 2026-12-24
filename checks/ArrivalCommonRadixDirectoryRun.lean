import ATL.Encoding.ArrivalCommonRadixDirectoryRun

/-! Start on the contiguous row directory. Supply both widths, but no row offsets. -/
namespace ATL.Checks.ArrivalCommonRadixDirectoryRun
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

def trial (g : Bare.Game) (u : Word) : Bool :=
  let x := Bare.attach g
  let t := 2*Driver.steps x
  let init := Driver.boot x u
  let last := Local.after Driver.prog (t-1) (Local.install init)
  let stop := Local.pulse Driver.prog last
  !Local.stopped Driver.prog last.phase && Local.stopped Driver.prog stop.phase &&
    agrees stop.tapes.menu u && agrees stop.tapes.dst (Driver.output x) &&
    Source.extract (Bare.bits g ++ u) == some (observe stop.tapes.dst,observe stop.tapes.menu) &&
    Local.run Driver.prog (t/2) init == Driver.result x u

set_option maxHeartbeats 0 in
#guard (List.range 3).all fun n => trial (sample 0 n) []

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => trial (sample 2 n) (putHeader n [false,true])

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Advance.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Driver.extracted
end ATL.Checks.ArrivalCommonRadixDirectoryRun
