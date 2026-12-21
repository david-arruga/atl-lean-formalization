import ATL.Encoding.ListedProjectExpandComparison
import ATL.Encoding.ArrivalSeparation

namespace ATL.Checks.ListedProjectExpand
open Encoding Encoding.Listed Encoding.Listed.Wire Encoding.Listed.Wire.Pull
open Project Forward

/-- Different label rows, a nonzero root, varying menu lengths and
many-to-one references. In the constant case state zero has no incoming edge. -/
def game (n : Nat) (constant : Bool) : Bare.Game where
  players := ⟨2,by decide⟩
  atoms := ⟨2,by decide⟩
  states := ⟨n+1,by omega⟩
  start := ⟨n,Nat.lt_succ_self _⟩
  rows i := {
    labels := #v[i.val == 0,i.val == n]
    menus := fun a => ⟨1+(i.val+a.val)%2,by omega⟩
    next := fun j => if constant then ⟨n,Nat.lt_succ_self _⟩ else
      ⟨(i.val+(j 0).val+2*(j 1).val)%(n+1),Nat.mod_lt _ (by omega)⟩ }

def check (g : Bare.Game) :=
  let d := Bare.table g
  let t := Expand.time d
  let a := Expand.run (t-1) (Expand.boot (Bare.encode d))
  let b := Expand.step a
  let w := b.2.aux.input.reverse
  let target := frame.bits (prefixOf (Forward.output (Bare.attach g)))
  a.1 == .next && b.1 == .done && w == target && b.2.aux.refs.isEmpty &&
    b.2.data.field == (Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict &&
    (frame.run w).1.any (fun x => x.2.isEmpty && frame.bits x.1 == w) &&
    t ≤ 200*((g.players.val+g.atoms.val)*d.states.val^3)

/-- info: true -/
#guard_msgs in
#eval [0,1,2,3,4,7,8].all fun n =>
  check (game n false) && check (game n true) && check (Bare.projectGame (Diagonal.game n))

def physical (g : Bare.Game) :=
  let t := Expand.Full.duration g
  let m := Expand.Full.execute (t-1) (Expand.Full.start (Bare.bits g))
  let z := Expand.Full.tick m
  let a := z.back.work.input
  let v := frame.bits (prefixOf (Forward.output (Bare.attach g)))
  !Expand.Full.halt m && Expand.Full.halt z && a.head == v.length &&
    a.cells 0 == none && a.cells (a.head+1) == none &&
    (List.range v.length).all (fun i => a.cells ((i : Int)+1) == v[i]?)

/-- info: true -/
#guard_msgs in
#eval [Bare.projectGame (Diagonal.game 0),game 1 true,game 2 false].all physical

end ATL.Checks.ListedProjectExpand
