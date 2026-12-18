import ATL.Complexity.ExactClock

/-! Decide satisfiability on exactly the globally mentioned players. -/
namespace ATL.Complexity.TightDecision
open Encoding DecisionLink DecisionSeq ExactClock TightTarget

abbrev extra := SATLayerResult.W - 21
abbrev prepare := AlphabetLift.extend extra ExactPrepare.machine
def machine := follow prepare SATFullDecision.machine

theorem decision : machine.DecidesWithin language time := by
  intro w
  obtain ⟨t,le,j,s,c,h⟩ := ExactPrepare.run w
  have q := AlphabetLift.call extra c
  rw [AlphabetLift.initial] at q
  unfold time
  cases e : SATInput.parse w with
  | none =>
    rw [e] at q
    exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),false,
      (initial (fail SATFullDecision.machine q)).1,by rw [language,ExactPrepare.rejected e]⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := h x e
    rw [e,AlphabetLift.initial] at q
    obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨d,hd,b,halt,ans⟩ := SATFullDecision.exponential (encodeFormula x.tight)
    have cap : d ≤ 2^(364*((encodeFormula x).length+2)^2) :=
      Nat.le_trans hd (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (encodeFormula_tight_le x) _) _)))
    rw [language,tightSAT_transfer,mapFormula_encode,suppliedSAT_iff]
    exact ⟨_,Nat.add_le_add le cap,b,(initial (pass q (FixedDecision.call halt))).1,ans⟩

theorem membership : InEXPTIME language :=
  InEXPTIME.of_bound ⟨_,_,machine,decision⟩ 365 2 bound

end ATL.Complexity.TightDecision
