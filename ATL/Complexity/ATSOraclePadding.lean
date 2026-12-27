import ATL.Complexity.ATSOraclePrefix
import ATL.Complexity.ATSSATProof
import ATL.Complexity.ATSService

/-! MC-011 candidate. One certificate length per original input,
independent of which query the supplied earlier bits lead to.
A terminal result uses no witness data. A SAT question uses the
first q.length bits and ignores the remaining padding. -/
namespace ATL.Complexity.ATSOracleTape
open Encoding ATSDialogue

def checkReply {S : Type} (z : Word) : Request S → Bool
  | .halt b => b
  | .ask q _ => (ATSSAT.check q (z.take q.length)).out

theorem padded (q : Word) (B : Nat) (h : q.length ≤ B) :
    ATSClauses.Binary.Yes q ↔
      ∃ z : Word, z.length = B ∧ (ATSSAT.check q (z.take q.length)).out = true := by
  constructor
  · intro y
    obtain ⟨v,l,t⟩ := ATSSAT.complete q y
    refine ⟨v ++ List.replicate (B-q.length) false,?_,?_⟩
    · rw [List.length_append,List.length_replicate]; omega
    · rw [← l,List.take_left]
      exact t
  · rintro ⟨z,_,e⟩
    exact ATSSAT.sound q _ e

theorem terminal_reply {S : Type} (b : Bool) (B : Nat) :
    b = true ↔ ∃ z : Word, z.length = B ∧ checkReply (S:=S) z (.halt b) = true :=
  ⟨fun h => ⟨List.replicate B false,List.length_replicate,h⟩,
    fun ⟨_,_,h⟩ => h⟩

end ATL.Complexity.ATSOracleTape
