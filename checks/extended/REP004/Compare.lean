import ATL.Encoding.ArrivalCommonRadixLedger

namespace ATL.Checks.ArrivalCommonRestricted
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
def broad (n : Nat) : Bare.Game where
  players := ⟨5,by decide⟩
  atoms := ⟨2,by decide⟩
  states := ⟨3,by decide⟩
  start := ⟨n % 3,Nat.mod_lt _ (by decide : 0 < 3)⟩
  rows s := {
    labels := #v[s.val == 0,s.val == 2]
    menus := fun a => ⟨1 + ((n / (3^a.val) + s.val) % 3),by omega⟩
    next := fun j => ⟨(s.val + (j 0).val + 2*(j 1).val + (j 2).val + 2*(j 3).val + (j 4).val)%3,Nat.mod_lt _ (by decide : 0 < 3)⟩
  }

def compare (g : Bare.Game) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s =>
    let v := Stream.wire x s
    let a := RadixRow.commands x s
    let b := Stream.commands x s
    let t := RadixRow.steps a
    let d := Stream.steps b
    Local.run RadixRow.machine t (RadixRow.boot a) == RadixRow.result v &&
    Local.run Stream.machine d (Stream.boot b) == Stream.result v &&
    t + (b.flatMap Stream.code).length ==
      d + (a.flatMap RadixRow.code).length + (a.map RadixRow.setup).sum &&
    2*d ≤ 46*v.length+4

set_option maxHeartbeats 0 in
#guard [0,5,11,17,40,52,61,73,81,119,121,136,188,207,222,238,242].all fun n => compare (broad n)
end ATL.Checks.ArrivalCommonRestricted
