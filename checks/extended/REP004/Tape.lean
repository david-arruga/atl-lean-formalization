import ATL.Encoding.ArrivalCommonRadixRow

namespace ATL.Checks.ArrivalCommonRadixRow
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted RadixRow

def actual (cs : List Command) (v : Word) : Bool :=
  let m := Local.after machine (2*steps cs - 1) (Local.install (boot cs))
  let z := Local.pulse machine m
  let t := z.tapes.out
  !(Local.stopped machine m.phase) && Local.stopped machine z.phase &&
    t.head == (v.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range v.length).all fun j => t.cells (t.head-j) == v[j]?

def mixed (n : Nat) : Bare.Game where
  players := ⟨3,by decide⟩
  atoms := ⟨2,by decide⟩
  states := ⟨2,by decide⟩
  start := ⟨0,by decide⟩
  rows s := {
    labels := #v[s.val == 0,s.val == 1]
    menus := fun a => ⟨1 + ((n / (3^a.val) + s.val) % 3),by omega⟩
    next := fun j => ⟨(s.val + (j 0).val + (j 1).val + (j 2).val)%2,Nat.mod_lt _ (by decide)⟩
  }



def row (n : Nat) : Bool :=
  let x := Bare.attach (mixed n)
  let s : State x := ⟨0,x.states.property⟩
  actual (commands x s) (wire x s)

set_option maxHeartbeats 0 in
#guard (List.range 27).all row
end ATL.Checks.ArrivalCommonRadixRow
