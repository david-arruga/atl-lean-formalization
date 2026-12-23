import ATL.Encoding.ArrivalCommonStrideRadices

namespace ATL.Checks.ArrivalCommonStrideSetup
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted Setup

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



def trial (x : GameInput) (s : State x) (a : Player x) (i : Act x s a) (tapes : Bool) :=
  let p := args x s a i
  let v := (Field.dest x.game.copies.length).list.bits (Forward.proposal x s a i)
  let t := steps p
  let q := Local.install p.start
  let test := fun n => Local.stopped prog (Local.after prog n q).phase
  Local.run prog (prepare p) p.start == send (Stride.plan x s a i).input &&
    Local.run prog t p.start == send ((Stride.plan x s a i).result v) &&
    (!tapes || (!(test (2*t-1)) && test (2*t)))

def game (n : Nat) (tapes : Bool) : Bool :=
  let x := Bare.attach (mixed n)
  (List.finRange x.states.val).all fun s =>
    (List.finRange x.players.val).all fun a =>
      (List.finRange (x.game.moveCount s a)).all fun i => trial x s a i tapes

set_option maxHeartbeats 0 in
#guard (List.range 27).all fun n => game n (n == 5 || n == 16)

end ATL.Checks.ArrivalCommonStrideSetup
