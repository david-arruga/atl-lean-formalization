import ATL.Encoding.ArrivalCommonRadixRow

namespace ATL.Checks.ArrivalCommonRadixRow
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted RadixRow

def trial (cs : List Command) (v : Word) (tapes := true) : Bool :=
  let t := steps cs
  let q := Local.install (boot cs)
  let stopped := fun j => Local.stopped machine (Local.after machine j q).phase
  Local.run machine t (boot cs) == result v &&
    (!tapes || (!(stopped (2*t-1)) && stopped (2*t)))

#guard trial [] []
#guard trial [.copy false,.copy true,.copy false] [false,true,false]

def game (g : Bare.Game) (tapes : Bool) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s => trial (commands x s) (wire x s) tapes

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
#guard (List.range 27).all fun n => game (mixed n) (n == 1 || n == 5)

end ATL.Checks.ArrivalCommonRadixRow
