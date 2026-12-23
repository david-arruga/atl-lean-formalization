import ATL.Encoding.ArrivalCommonTranslation

namespace ATL.Checks.ArrivalCommonTranslation
open Encoding Encoding.Listed Encoding.Listed.Forward Common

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

def tapeEq (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && (List.range (w.length+2)).all fun i =>
    t.cells i == Physical.cells w i

def trial (g : Bare.Game) : Bool :=
  let d := Bare.table g
  let y := Common.encode (Common.compact g)
  let t := Pipeline.time g
  let x := Pipeline.start (Bare.bits g)
  let ready := Pipeline.run (Gate.time (Bare.attach g)) x
  let switched := Pipeline.tick ready
  let pending := Pipeline.run (Writer.ticks d - 1) switched
  let last := Pipeline.tick pending
  !Pipeline.halted ready && !Pipeline.halted switched &&
    tapeEq ready.upstream.back.work.input (Bare.encode d) &&
    tapeEq switched.upstream.back.work.input (Bare.encode d) &&
    !Pipeline.halted pending && Pipeline.halted last &&
    tapeEq last.extras.hits y && tapeEq last.upstream.back.work.input [] &&
    t == Gate.time (Bare.attach g) + 1 + Writer.ticks d && t ≤ 1312*(Bare.bits g).length^3

def suffixTrial (g : Bare.Game) : Bool :=
  let d := Bare.table g
  let s := [true,false,true]
  let x := Writer.boot (Bare.encode d ++ s)
  let endState := Local.run Writer.prog (Writer.cost d + 1) x
  endState == Writer.target d s

#guard [0,1,2,3,4,8].all fun n => trial (Bare.projectGame (Measure.one n))
#guard [0,1,2,3,6,9,12,15].all fun m => trial (game m 173)
#guard [0,1,2,3,4].all fun n => trial (Common.family n)
#guard (List.range 16).all fun m => (List.range 256).all fun t => suffixTrial (game m t)

#print axioms ATL.Encoding.Listed.Forward.Common.Writer.transfer
#print axioms ATL.Encoding.Listed.Forward.Common.Pipeline.comparison
end ATL.Checks.ArrivalCommonTranslation
