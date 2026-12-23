import ATL.Encoding.ArrivalCommonBlocks

namespace ATL.Checks.ArrivalCommonBlocks
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted Blocks

def three (l m r : Nat) : Menus 3 :=
  fun i => ⟨(if i.val = 0 then l else if i.val = 1 then m else r)+1,Nat.succ_pos _⟩

def checkMenu {k : Nat} (d : Menus k) (z : Nat) : Bool :=
  (List.finRange k).all fun a =>
    (List.finRange (d a).val).all fun i =>
      indices d a i z ==
        ((fullProfiles d).filter fun j => j a == i).map (fun j => z + ProfileRank.rank d j)

#guard runs 9 2 6 3 == [9,10,11,15,16,17]
#guard runs 9 3 1 1 == [9,10,11]
#guard runs 9 0 7 3 == []

set_option maxHeartbeats 0 in
#guard (List.range 4).all fun l => (List.range 4).all fun m =>
  (List.range 4).all fun r => checkMenu (three l m r) 7

def trial (g : Bare.Game) : Bool :=
  let x := Bare.attach g
  (List.finRange x.states.val).all fun s =>
    (List.finRange x.players.val).all fun a =>
      (List.finRange (x.game.moveCount s a)).all fun i =>
        Blocks.emit x s a i == Forward.proposal x s a i

set_option maxHeartbeats 0 in
#guard (List.range 6).all fun n => trial (Common.family n)

end ATL.Checks.ArrivalCommonBlocks
