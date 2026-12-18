import ATL.Complexity.SerialHardness

/-! EXPTIME-completeness for finite CGS satisfiability with a supplied
positive player signature. Both halves concern the same binary language. -/
namespace ATL.Complexity.SuppliedComplete
open Encoding HardWriter

theorem reduction {L : Language} (h : InEXPTIME L) :
    LogSpaceReduces L SATInput.language := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h
  exact ⟨target M k,HardFullWriter.writer M k,
    fun w => (HardWord.correct ..).trans (hm w)⟩

theorem onePlayer {L : Language} (h : InEXPTIME L) :
    LogSpaceReduces L (fun w => fixedSAT 1 w = true) := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h
  refine ⟨target M k,HardFullWriter.writer M k,fun w => ?_⟩
  dsimp only
  rw [fixedSAT_iff]
  constructor
  · rintro ⟨x,eq,_,sat⟩
    exact (hm w).mp ((HardWord.correct ..).mp ⟨x,eq,sat⟩)
  · intro l
    exact ⟨HardWord.input M w ((w.length+2)^k),rfl,rfl,
      (CTL.Formula.finiteSatisfiable_toInput _).mpr ((hm w).mpr l)⟩

theorem hard : Hard SATInput.language :=
  hard_of_writer HardFullWriter.timed

theorem complete : InEXPTIME SATInput.language ∧ Hard SATInput.language :=
  complete_of_writer HardFullWriter.timed

theorem executable : InEXPTIME (fun w => suppliedSAT w = true) ∧
    Hard (fun w => suppliedSAT w = true) := by
  have same : (fun w => suppliedSAT w = true) = SATInput.language :=
    funext fun w => propext (suppliedSAT_iff w)
  rw [same]
  exact complete

theorem pipeline {L : Language} (h : InEXPTIME L) :
    ∃ f, LogSpaceMap f ∧ Timed f ∧ ∀ w, (suppliedSAT (f w) = true ↔ L w) ∧
      ∃ t ≤ 2^(364*((f w).length+2)^2), ∃ b,
        SATFullDecision.machine.FirstHalt (f w) t b ∧ (b = true ↔ L w) := by
  obtain ⟨f,writer,correct⟩ := reduction h
  refine ⟨f,writer,ofSpace writer,fun w => ?_⟩
  obtain ⟨t,le,b,halt,answer⟩ := SATFullDecision.exponential (f w)
  exact ⟨(suppliedSAT_iff _).trans (correct w),t,le,b,halt,answer.trans (correct w)⟩

end ATL.Complexity.SuppliedComplete
