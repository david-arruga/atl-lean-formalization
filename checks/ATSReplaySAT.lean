import ATL.Complexity.ATSReplaySATRuns

namespace ATL.Complexity.ATSReplaySAT.Tests
open Encoding ATSClauses.Binary

/-- Observe the actual machine, with no parse step in the observation. -/
private def accept (q z : Word) (fuel : Nat := 300) :=
  program.answer (program.runFrom (entry q z) fuel).control

private def x : Lit := ([],true)
private def y : Lit := ([false],true)
private def v : Lit := ([false,true],true)
private def neg (a : Lit) : Lit := (a.1,!a.2)
private def unitRow (a : Lit) : Triple := three a a a

#guard accept [] [] == some false
#guard accept [false] [] == some true
#guard accept [false,false] [true] == some false
#guard accept [true] [true] == some false
#guard accept [true,true] [true] == some false
#guard accept [true,false] [] == some false
#guard accept [true,false,true,false,true,false] [] == some false
#guard accept (true :: rowBits (unitRow x)) [true] == some false
#guard accept (printForm [unitRow x] ++ [true]) [true] == some false
#guard accept (printForm [unitRow x]) [false,true,true] == some false
#guard accept (printForm [unitRow x]) [true,false,false] == some true
#guard accept (printForm [unitRow x]) [] == some false
#guard accept (printForm [unitRow (neg x)]) [] == some true
#guard accept (printForm [unitRow y]) [true,false,true] == some true
#guard accept (printForm [three x y v]) [false,true] == some true
#guard accept (printForm [three x y v]) [false,false,true] == some true
#guard accept (printForm [three x y v]) [false,false,false,true] == some false
#guard accept (printForm [three v y x]) [false,true,false] == some true
#guard accept (printForm [three v y x]) [false,false,true] == some true
#guard accept (printForm [three v y (neg x)]) [false,false] == some true
#guard accept (printForm [unitRow x, unitRow (neg x)]) [true,false,false,false] == some false
#guard accept (printForm [unitRow x, unitRow y]) [true,false,false,true] 700 == some true
#guard accept (printForm [unitRow x, unitRow y]) [true,true,true] 700 == some false
#guard accept (printForm [unitRow x, unitRow y]) [false,true] 0 == none

example (q z : Word) : ∃ t ≤ 64*(q.length+1)^2, accept q z t =
    some (ATSSAT.check q (z.take q.length)).out := answer q z

example (q z : Word) : (check q z).out = true → Yes q := by
  rw [agreement]
  exact ATSSAT.sound _ _

example (q : Word) : Yes q ↔ ∃ z, z.length = q.length ∧ (check q z).out = true := by
  constructor
  · intro h
    obtain ⟨z,l,e⟩ := ATSSAT.complete _ h
    exact ⟨z,l,by rw [agreement,← l,List.take_length]; exact e⟩
  · rintro ⟨z,_,e⟩
    rw [agreement] at e
    exact ATSSAT.sound _ _ e

end ATL.Complexity.ATSReplaySAT.Tests
