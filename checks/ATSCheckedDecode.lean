import ATL.Complexity.ATSCheckedDomain

namespace ATL.Complexity.ATSPromise.Syntax.Tests
open Encoding Listed

private def scan (w : Word) (n : Nat) :=
  let v := scanner.runFrom (entry 2 3 n 1 w) (2*w.length+1)
  (v.stacks .src,v.stacks .slots)

private def a : InputFormula 2 3 := .atom 2
private def c := #v[false,true]
private def tree : InputFormula 2 3 :=
  .until c (.disj (.neg a) (.next c a)) (.always c a)
private def bits := putTree tree []
#guard scan bits 0 == (bits,[true])
#guard scan bits 1 == (bits.drop 5,[true,true])
#guard scan bits 2 == (bits.drop 8,[true,true,true])
#guard scan bits 8 == ([],[])
#guard scan (bits ++ [false,true]) 20 == ([false,true],[])
#guard (readTree 2 3 bits).isSome
#guard !(readTree 2 3 bits.dropLast).isSome
#guard !(readTree 2 3 [false,false,false,true,true]).isSome
#guard !(readTree 2 3 [true,true,false]).isSome
#guard !(readTree 2 3 [true,true,true]).isSome
#guard !(readTree 2 3 [true,false,true,false]).isSome

private def r : Listed.Row 2 3 1 :=
  ⟨#v[false,true,false], fun _ => [[]],by intro; decide⟩
private def s : Source := ⟨⟨2,by decide⟩,⟨3,by decide⟩,⟨1,by decide⟩,0,fun _ => r,tree⟩
#guard (Wire.decode (Wire.encode s)).isSome
#guard !(Wire.decode (Wire.encode s ++ [false])).isSome
#guard !(Wire.decode (Wire.encode s).dropLast).isSome
#guard !(Wire.decode []).isSome
#guard !(Wire.decode (Wire.frame.bits (Wire.prefixOf s))).isSome
#guard !(Wire.decode (Wire.frame.bits (Wire.prefixOf s) ++ [false,false,false,true,true])).isSome

example : InvalidCode (Wire.encode s) := by
  refine ⟨s,(Wire.decode_iff ..).mpr rfl,?_⟩
  intro valid
  let j : r.Profile := fun i => ⟨0,r.positive i⟩
  obtain ⟨t,g⟩ := valid ⟨0,s.states.property⟩ j
  have h : t ∈ ([] : List (Fin 1)) := (g t).mpr rfl ⟨0,s.players.property⟩
  exact List.not_mem_nil h

example : InP Parsed := syntaxInP
example : InNP (fun w => ¬ ATSSNSAT.Input.Legal w) := illegalNP

end ATL.Complexity.ATSPromise.Syntax.Tests
