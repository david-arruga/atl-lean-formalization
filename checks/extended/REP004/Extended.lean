import ATL.Encoding.ArrivalCommonRadixDirectory

namespace ATL.Checks.ArrivalCommonRadixDirectory
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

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



def check (g : Bare.Game) (suffix : Word) : Bool :=
  let x := Bare.attach g
  let cs := Restricted.Source.allRows x
  let v := Restricted.Source.dictionaryBits g
  let src := Bare.bits g ++ suffix
  match Restricted.Source.extract src with
  | none => false
  | some (w,r) =>
    r == suffix && w == cs.flatMap RadixRow.code &&
      Local.run RadixRow.machine (RadixRow.steps cs) (RadixRow.waiting w []) ==
        RadixRow.result v &&
      (List.finRange x.states.val).all fun s =>
        Restricted.Source.compile x.players.val x.atoms.val (Direct.base x s) x.game.copies.length
          ((x.rows s).bits ++ suffix) ==
          some ((RadixRow.commands x s).flatMap RadixRow.code,
            Restricted.Source.rest (x.rows s) suffix)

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

set_option maxHeartbeats 0 in
#guard (List.range 243).all fun n => check (broad n) (putHeader (n%11) [true,false,true])

end ATL.Checks.ArrivalCommonRadixDirectory
