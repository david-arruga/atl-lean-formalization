import ATL.Encoding.RelationStreamClock
import checks.RelationPhysical

namespace ATL.Checks.RelationStreams
open Encoding Encoding.Listed Forward Relation VM
open RelationPhysical (matchesTape)

def exampleGame (a b : Nat) : Bare.Game :=
  let two : Block.Positive := ⟨2,by decide⟩
  let three : Block.Positive := ⟨3,by decide⟩
  ⟨two,two,three,⟨1,by decide⟩,fun i =>
    ⟨#v[i == 2, i != 1],
      fun j => ⟨(if j == 0 then (a+i.val)%3 else (b+2*i.val)%4)+1,by omega⟩,
      fun m => ⟨((m 0).val + 2*(m 1).val+i.val)%3,Nat.mod_lt _ (by decide : 0 < 3)⟩⟩⟩

def trial (x : Bare.Game) (v : Word) :=
  let w := Bare.bits x
  let n := Streams.time x
  let s := Streams.start (w ++ v)
  let t := Local.after Streams.prog (2*n-1) (Local.install s)
  let u := Local.pulse Streams.prog t
  n ≤ Streams.budget w.length && Local.execute Streams.prog n s == Streams.output x v &&
    !Local.stopped Streams.prog t.phase && Local.stopped Streams.prog u.phase &&
    matchesTape v u.tapes.right && matchesTape (Streams.menus x).reverse u.tapes.out &&
    matchesTape (Streams.destinations x).reverse u.tapes.pending &&
    matchesTape (Streams.labels x).reverse u.tapes.size &&
    matchesTape (putIndex x.start []).reverse u.tapes.left

/-- info: true -/
#guard_msgs in
#eval (List.range 3).all fun a => (List.range 4).all fun b =>
  [[],[true],[false,true,false]].all (trial (exampleGame a b))

/-- info: true -/
#guard_msgs in
#eval let x := exampleGame 0 0
      Streams.labels x == [false,true,false,false,true,true] &&
        Streams.labels x == Streams.labels (exampleGame 1 0) &&
        Streams.destinations x != Streams.destinations (exampleGame 1 0) &&
        Streams.menus x != Streams.menus (exampleGame 1 0)

end ATL.Checks.RelationStreams
