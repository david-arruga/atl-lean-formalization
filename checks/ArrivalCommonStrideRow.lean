import ATL.Encoding.ArrivalCommonStrideRow

namespace ATL.Checks.ArrivalCommonStrideRow
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted Stream

def trial (cs : List Command) (v : Word) : Bool :=
  let t := steps cs
  let q := Local.install (boot cs)
  let stopped := fun j => Local.stopped machine (Local.after machine j q).phase
  Local.run machine t (boot cs) == result v &&
    !(stopped (2*t-1)) && stopped (2*t)

#guard trial [] []
#guard trial [.copy false,.copy true,.cell ⟨0,3,2,1,1⟩] [false,true,false]

def game (g : Bare.Game) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s => trial (commands x s) (wire x s)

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


set_option maxHeartbeats 0 in
#guard [0,1,5,13,16,19,26].all fun n => game (mixed n)

end ATL.Checks.ArrivalCommonStrideRow
