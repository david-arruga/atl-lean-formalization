import ATL.Complexity.FreshClock

/-! Composition on a single tape. Successful scans may still leave
an ill-shaped forest, which the full SAT parser rejects. -/
namespace ATL.Complexity.GeneralDecision
open Encoding DecisionLink DecisionSeq FreshPrepare FreshPayload FreshClock

abbrev extra := SATLayerResult.W - 9
abbrev prepare := AlphabetLift.extend extra FreshPrepare.machine
def machine := follow prepare SATFullDecision.machine

theorem decision : machine.DecidesWithin GeneralHard.language time := by
  intro w
  obtain ⟨t,le,ok,j,s,c,h⟩ := FreshPrepare.run w
  have q := AlphabetLift.call extra c
  rw [AlphabetLift.initial] at q
  unfold time
  cases ok with
  | false =>
    have bad : generalSAT w = false := h
    exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),false,
      (initial (fail SATFullDecision.machine q)).1,by rw [GeneralHard.language,bad]⟩
  | true =>
    obtain ⟨v,rfl,rfl,len,same⟩ := h
    rw [AlphabetLift.initial] at q
    obtain ⟨d,hd,b,halt,ans⟩ := SATFullDecision.exponential v
    have cap : d ≤ 2^(364*(2*w.length+1+2)^2) :=
      Nat.le_trans hd (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    rw [GeneralHard.language,same,suppliedSAT_iff]
    exact ⟨_,Nat.add_le_add le cap,b,(initial (pass q (FixedDecision.call halt))).1,ans⟩

theorem membership : InEXPTIME GeneralHard.language :=
  InEXPTIME.of_bound ⟨_,_,machine,decision⟩ 1467 2 bound

end ATL.Complexity.GeneralDecision
