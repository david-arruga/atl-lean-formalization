import ATL.Complexity.ATSPairSATProjection

namespace ATL.Complexity.ATSPairSAT.Tests
open Encoding ATSClauses.Binary ATSVerifier.Family

private def x : Lit := ([false,true],true)
private def y : Lit := ([],true)
private def neg (v : Lit) : Lit := (v.1,!v.2)
private def unitRow (v : Lit) := three v v v
private def ask (q z : Word) (t : Nat := 512) := program.observe (pair q z) t

#guard program.observe [] 1 == some false
#guard program.observe [true,true] 2 == none
#guard program.observe [true,true] 3 == some false
#guard program.observe [true,true,false,true] 5 == some false
#guard ask [] [] == some false
#guard ask [false] [] == some true
#guard ask [false] [false,false,true] == some true
#guard ask [false,false] [true] == some false
#guard ask [true] [] == some false
#guard ask (printForm [unitRow x]) [true] == some true
#guard ask (printForm [unitRow x]) [] == some false
#guard ask (printForm [unitRow (neg x)]) [] == some true
#guard ask (printForm [unitRow x]) (true :: List.replicate 39 false) == some true
#guard ask (printForm [unitRow x]) (false :: List.replicate 39 true) == some false
#guard ask (printForm [unitRow x,unitRow (neg x)]) [true,false,true,false] 1024 == some false
#guard ask (printForm [unitRow x,unitRow y]) [true,false,false,true] 1024 == some true
#guard ask (printForm [unitRow x,unitRow y]) [true,true,true] 1024 == some false

example (u : Word) (h : splitPair u = none) :
    program.compile.observe u (306*(u.length+2)^4) = some false := by
  apply (machine.rejects u (Nat.le_refl _)).mpr
  simp [language,check,h]

example (w : Word) :
    Yes w ↔ ∃ z : Word, z.length ≤ w.length+2 ∧ language (pair w z) := by
  simpa only [Bounded.projection,Nat.pow_one] using projected w

example : Bounded.Verifiable Yes := verifiable

end ATL.Complexity.ATSPairSAT.Tests
