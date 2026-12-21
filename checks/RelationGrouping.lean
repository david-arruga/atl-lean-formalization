import ATL.Encoding.RelationGroupWitness
import checks.RelationStreams

namespace ATL.Checks.RelationGrouping
open Encoding Encoding.Listed Forward Relation VM Group RelationCheck

def check (x : Bare.Game) (v : Nat) :=
  let m := fun i : Fin x.players.val => v.testBit i.val
  (List.finRange x.states.val).all fun s =>
    let r := x.rows s
    let l := lines r
    let a := groups (Group.mask m) l
    let b := proposals (Bare.attach x).game m s
    a == b.map (List.map Fin.val) && a.flatten.length == entries r.menus &&
      actions l == Layer.stream (ActionBits.store r.menus) &&
      destinations l == Numeral.unary (Numeral.targets r)

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all (check Witness.game) &&
  (List.range 3).all fun a => (List.range 4).all fun b =>
    (List.range 4).all (check (RelationStreams.exampleGame a b))

/-- info: true -/
#guard_msgs in
#eval let l := lines Witness.row
      let m := Group.mask Witness.coalition
      groups m l == [[0,2],[1,3],[4,6],[5,7]] &&
        groups [false,false,false] l == [List.range 8] &&
        groups [true,true,true] l == (List.range 8).map (fun i => [i]) &&
        groups m (l.map fun x => (x.1,0)) == List.replicate 4 [0,0]

end ATL.Checks.RelationGrouping
