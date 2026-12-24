import ATL.Encoding.ArrivalCommonRadixReadback

/-! Enter on one tape only. Include a table with action-dependent destinations.
The suffix can itself start with more valid fields. -/
namespace ATL.Checks.ArrivalCommonRadixHandoff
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
  let z := Join.boot w
  let t := 2*Join.steps g
  let last := Local.after Join.prog (t-1) (Local.install z)
  let stop := Local.pulse Join.prog last
  !Local.stopped Join.prog last.phase && Local.stopped Join.prog stop.phase &&
    agrees stop.tapes.right u && agrees stop.tapes.out (Source.dictionaryBits g) &&
    Local.run Join.prog (t/2) z == Join.result u (Source.dictionaryBits g)

set_option maxHeartbeats 0 in
#guard check (game 0 0 0 0) []

set_option maxHeartbeats 0 in
#guard check (game 0 1 1 2) [false,true,true,false]

set_option maxHeartbeats 0 in
#guard [0,1,3,4].all fun n => check (game 1 1 0 n) (Bare.bits (game 0 0 0 0))

-- This start is internal. Each location has a different label mask.
def varied : Bare.Game where
  players := ⟨2,by decide⟩
  atoms := ⟨3,by decide⟩
  states := ⟨3,by decide⟩
  start := ⟨1,by decide⟩
  rows s := {
    labels := Vector.ofFn fun a => a.val == s.val
    menus := fun a => ⟨1 + ((s.val+a.val) % 2), by omega⟩
    next := fun h => ⟨(s.val+(h ⟨0,by decide⟩).val+2*(h ⟨1,by decide⟩).val) % 3,
      Nat.mod_lt _ (by decide)⟩
  }

set_option maxHeartbeats 0 in
#guard check varied [false,true,true,false]

set_option maxHeartbeats 0 in
#guard check (game 2 1 0 13) [false,false,true]

set_option maxHeartbeats 0 in
#guard check (game 2 1 0 0) [true,false,true]

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.readback
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Join.physical
end ATL.Checks.ArrivalCommonRadixHandoff
