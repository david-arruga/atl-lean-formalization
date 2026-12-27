import ATL.Complexity.ATSAdaptiveOracle
import ATL.Complexity.ATSAdaptiveFlip

namespace ATL.Complexity.ATSOracleTape.Adaptive.Tests
open Encoding ATSStack

/- The language is the set of words whose last bit is true
with a nontrivial left move to inspect that bit. -/
private def machine : Machine 5 1 where
  start := 0
  answer q := if q.val < 3 then none else some (q.val == 3)
  transition q s :=
    if q.val == 0 then
      if s == .blank then ⟨1,.work 0,.left⟩ else ⟨0,s,.right⟩
    else if q.val == 1 then ⟨if s == .input true then 2 else 4,s,.right⟩
    else ⟨if s == .work 0 then 3 else 4,s,.stay⟩

private def drive (q z : Word) (k : Nat := 0) :=
  let p := inspector machine k
  p.answer (p.runFrom (startAt 5 1 k q z) 200).control

#guard (Ordinary.program machine).observe [] 1 == none
#guard (Ordinary.program machine).observe [] 3 == some false
#guard (Ordinary.program machine).observe [false,true] 6 == some true
#guard (Ordinary.program machine).observe [true,false] 5 == some false
#guard drive [] [] == some false
#guard drive [] [false] == some false
#guard drive [true] [false] == some true
#guard drive [] [true,false,true] == some true
#guard drive [true] [true,false,false,true] == some false
#guard drive [] [true,false,true,false,false] == some true
#guard drive [] [true,true,false,true,true] == some false
#guard drive [] [true,true,false,true,true] 1 == some true
#guard drive [] [true,true,false,true] 1 == some false
#guard drive [] [true,true,true,false,true,true,true] 1 == some false
#guard drive [false] [true,true,true,false,true,true,true] 1 == some true
#guard observe InDelta2P.echo (fun q => q.isEmpty) [] 1 == some true
#guard observe InDelta2P.echo (fun q => q.isEmpty) [true] 1 == none
#guard observe InDelta2P.echo (fun q => q == [true,false]) [true,false] 3 == some true
#guard observe (flip InDelta2P.echo) (fun q => q == [true,false]) [true,false] 3 == some false

example : InNP ATSClauses.Binary.Yes := ATSPairSAT.verifiable

example : InDelta2P (complement ATSClauses.Binary.Yes) :=
  (InDelta2P.of_inNP ATSPairSAT.verifiable).complement_closed

example (L : Language) (h : InDelta2P L) : ATSSequential.Verifiable L := h.sequential

example (O : Word → Bool) (V : Language) (k e : Nat)
    (dec : machine.DecidesWithin V (fun n => (n+2)^e))
    (h : ∀ q, O q = true ↔ ATSVerifier.Family.Bounded.projection V k q) :
    ATSDialogue.Checks (controller InDelta2P.echo (clock 1)) O
      (Adaptive.language InDelta2P.echo 1 machine e k) 2 (width 1 k) :=
  checks _ _ _ _ _ _ dec h

end ATL.Complexity.ATSOracleTape.Adaptive.Tests
