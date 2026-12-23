import ATL.Encoding.ArrivalCommonStrideCell

namespace ATL.Checks.ArrivalCommonStride
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted Stride

/-- Check the complete stack state and both sides of the physical halt. -/
def trial (p : Plan) (v : Word) : Bool :=
  let t := p.ticks
  let q := Local.install p.input
  let stopped := fun j => Local.stopped prog (Local.after prog j q).phase
  Local.run prog (t/2) p.input == p.result v &&
    !(stopped (t-1)) && stopped t

def raw (n w b x y : Nat) : Bool :=
  let p : Plan := ⟨n,w,b,x,y⟩
  trial p p.word

-- No blocks, empty intervals, register overflow, long carry and a wide gap.
set_option maxHeartbeats 0 in
#guard raw 0 2 4 3 2 && raw 2 0 4 2 1 && raw 1 4 2 0 0 &&
  raw 2 2 9 255 237 && raw 3 1 12 0 1023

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

def game (g : Bare.Game) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s =>
    (List.finRange x.players.val).all fun a =>
      (List.finRange (x.game.moveCount s a)).all fun i =>
        trial (plan x s a i)
          ((Field.dest x.game.copies.length).list.bits (Forward.proposal x s a i))

set_option maxHeartbeats 0 in
#guard [0,5,13,19,26].all fun n => game (mixed n)

end ATL.Checks.ArrivalCommonStride
