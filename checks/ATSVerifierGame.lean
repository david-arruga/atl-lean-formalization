import ATL.Complexity.ATSVerifierGame

namespace ATL.Complexity.ATSVerifier.GameTests
open Encoding ATSClauses ATSOnWords
private def halt (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

example (w : Word) (p H : Nat) (h : 2*w.length+1+p ≤ H) :
    Pre (toGame (halt true) H p w).out := by
  apply (game _ _ _ _ h).pre.mpr
  exact ⟨List.replicate p false,List.length_replicate,rfl⟩

example (w : Word) (p H : Nat) (h : 2*w.length+1+p ≤ H) :
    ¬ Holds (toGame (halt false) H p w).out := by
  rw [(game _ _ _ _ h).2]
  rintro ⟨_,_,e⟩
  exact Bool.noConfusion (Option.some.inj (show some false = some true from e))

private def empty : CNF.Form 0 := []
private def bot : CNF.Form 0 := [[]]
private def right (f : CNF.Form 0) : Option Bool := do
  let g ← Listed.Wire.decode (CNF.toGame f).out
  let x ← g.compile
  return modelCheck x

#guard right empty == some true
#guard right bot == some false
#guard (CNF.toGame bot).cost ≤ 48*2+19+65536*(2*2+1)^3
#guard (CNF.toGame empty).cost ≤ 48+19+65536*3^3

end ATL.Complexity.ATSVerifier.GameTests
