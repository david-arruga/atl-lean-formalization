import ATL.Encoding.ArrivalCommonRadixCompilerPhysical

/-! Enter on one tape only. Include a table with action-dependent destinations.
The suffix can itself start with more valid fields. -/
namespace ATL.Checks.ArrivalCommonRadixCompiler
open Encoding Encoding.Listed Encoding.Listed.Forward Common Restricted
open Wire.Pull.Project.Expand

def game (k p q n : Nat) : Bare.Game where
  players := ⟨k+1,by omega⟩
  atoms := ⟨p+1,by omega⟩
  states := ⟨q+1,by omega⟩
  start := ⟨q,Nat.lt_succ_self q⟩
  rows s := {
    labels := Vector.ofFn fun a => (a.val+s.val+n) % 2 == 0
    menus := fun a => ⟨1 + (n / (3^a.val) + s.val) % 3,by omega⟩
    next := fun _ => ⟨(s.val+1) % (q+1),Nat.mod_lt _ (by omega)⟩
  }

def agrees (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && t.cells 0 == none && t.cells (t.head+1) == none &&
    (List.range w.length).all fun j => t.cells (t.head-Int.ofNat j) == w[j]?

def check (g : Bare.Game) (u : Word) : Bool :=
  let w := Bare.bits g ++ u
  let z := Compiler.boot w
  let t := 2*Compiler.steps g
  let last := Compiler.after (t-1) (Compiler.install z)
  let stop := Compiler.pulse last
  !Compiler.halted last.phase && Compiler.halted stop.phase &&
    agrees stop.work.input u && agrees stop.tapes.core.out (encode (compact g)) &&
    Compiler.run (t/2) z == Compiler.result u g &&
    (Common.read (encode (compact g) ++ u)).isSome

set_option maxHeartbeats 0 in
#guard check (game 0 0 0 0) []

set_option maxHeartbeats 0 in
#guard check (game 0 1 1 2) [false,true,true,false]

set_option maxHeartbeats 0 in
#guard [0,1,3,4].all fun n => check (game 1 1 0 n) (Bare.bits (game 0 0 0 0))

-- This start is internal. Each location has a different label mask.
def varied : Bare.Game where
  players := ⟨2,by decide⟩
  atoms := ⟨3,by decide⟩
  states := ⟨3,by decide⟩
  start := ⟨1,by decide⟩
  rows s := {
    labels := Vector.ofFn fun a => a.val == s.val
    menus := fun a => ⟨1 + ((s.val+a.val) % 2), by omega⟩
    next := fun h => ⟨(s.val+(h ⟨0,by decide⟩).val+2*(h ⟨1,by decide⟩).val) % 3,
      Nat.mod_lt _ (by decide)⟩
  }

set_option maxHeartbeats 0 in
#guard check varied [false,true,true,false]

set_option maxHeartbeats 0 in
#guard check (game 2 1 0 13) [false,false,true]

set_option maxHeartbeats 0 in
#guard check (game 2 1 0 0) [true,false,true]

-- Two independent changes that the dictionary alone cannot see.
def binary (i a b : Fin 2) : Bare.Game where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := i
  rows s := {
    labels := Vector.ofFn fun _ => s.val == 1
    menus := fun _ => ⟨1,by decide⟩
    next := fun _ => if s.val == 0 then a else b
  }

def bits (s : String) : Word := s.toList.map (· == '1')

#guard Writer.preamble (Bare.table (binary 0 0 1)) == bits "101011110110000101"
#guard Writer.preamble (Bare.table (binary 0 1 1)) == bits "101011110110000111"
#guard Writer.preamble (Bare.table (binary 1 0 1)) == bits "101011110110010101"
set_option maxHeartbeats 0 in
#guard (List.finRange 2).all fun i => (List.finRange 2).all fun a =>
  (List.finRange 2).all fun b =>
    Source.dictionaryBits (binary i a b) == Source.dictionaryBits (binary 0 0 1) &&
    check (binary i a b) (Bare.bits (binary b i a))

#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.readback
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.finite
#print axioms ATL.Encoding.Listed.Forward.Common.Restricted.Compiler.physical
end ATL.Checks.ArrivalCommonRadixCompiler
