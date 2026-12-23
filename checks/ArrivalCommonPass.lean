import ATL.Encoding.ArrivalCommonPass

namespace ATL.Checks.ArrivalCommonPass
open Encoding Encoding.Listed Encoding.Listed.Forward

def game (mask table : Nat) : Bare.Game where
  players := ⟨2, by decide⟩
  states := ⟨2, by decide⟩
  atoms := ⟨1, by decide⟩
  start := 1
  rows s := {
    labels := #v[decide (s.val = 1)]
    menus := fun a => ⟨if mask.testBit (2*s.val+a.val) then 2 else 1,
      by split <;> decide⟩
    next := fun j => if table.testBit (4*s.val+2*(j 0).val+(j 1).val) then 1 else 0 }

def trial (mask table : Nat) : Bool :=
  let d := Bare.table (game mask table)
  let r := d.dict (d.ref ⟨0, d.states.property⟩)
  let suffix := [true, false, true]
  let output := [false, false]
  let input := (Common.RowPass.inputField d.players.val d.atoms.val d.states.val
    d.atoms.property).bits r ++ suffix
  Common.RowPass.run d.players.val d.atoms.val d.states.val d.atoms.property input output ==
    some (suffix, (Common.RowPass.outputField d.players.val d.atoms.val d.states.val
      d.atoms.property).bits (Common.pack r) ++ output)

def dictionaryTrial (mask table : Nat) : Bool :=
  let d := Bare.table (game mask table)
  let rows := (List.finRange d.keys.val).map d.dict
  let suffix := [true, false]
  let output := [false]
  Common.RowPass.runList d.players.val d.atoms.val d.states.val d.atoms.property rows
      ((Shared.dictionary d.players d.atoms d.states d.keys).bits d.dict ++ suffix) output ==
    some (suffix, (rows.reverse.flatMap fun r =>
      (Common.RowPass.outputField d.players.val d.atoms.val d.states.val
        d.atoms.property).bits (Common.pack r)) ++ output)

#guard (List.range 16).all fun mask => (List.range 256).all (trial mask)

#guard (List.range 16).all fun mask => (List.range 256).all (dictionaryTrial mask)

#guard
  let d := Bare.table (game 3 173)
  let r := d.dict (d.ref ⟨0, d.states.property⟩)
  (Common.pack r).targets == [] &&
    (List.finRange d.players.val).all fun a => (Common.pack r).slots a == r.moves a

#guard
  let d := Bare.table (game 0 173)
  let r := d.dict (d.ref ⟨0, d.states.property⟩)
  let a : Fin d.players.val := ⟨0, d.players.property⟩
  Common.select r == some a &&
    (Common.pack r).targets == (r.moves a).head!

#print axioms Common.RowPass.exact
#print axioms Common.RowPass.exact_list
#print axioms Common.RowPass.table_input
#print axioms Common.RowPass.exact_dictionary
#print axioms Common.RowPass.selected_singleton
#print axioms Common.RowPass.selected_targets
#print axioms Common.RowPass.selected_slots
#print axioms Common.RowPass.no_singleton_select
#print axioms Common.RowPass.no_singleton_pack
#print axioms Common.RowPass.no_singleton_exact

end ATL.Checks.ArrivalCommonPass
