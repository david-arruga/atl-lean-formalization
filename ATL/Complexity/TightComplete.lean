import ATL.Complexity.TightDecision

/-! EXPTIME-completeness of tight satisfiability on finite CGSs.
A positive carrier must consist exactly of the named players. -/
namespace ATL.Complexity.TightComplete
open Encoding HardWriter

theorem complete :
    InEXPTIME (fun w => tightSAT w = true) ∧ Hard (fun w => tightSAT w = true) :=
  ⟨TightDecision.membership,TightHard.hard⟩

theorem exponential :
    TightDecision.machine.DecidesWithin TightTarget.language (fun n => 2^(365*(n+2)^2)) :=
  TightDecision.decision.mono ExactClock.bound

theorem pipeline {L : Language} (h : InEXPTIME L) :
    ∃ f, LogSpaceMap f ∧ Timed f ∧ ∀ w, (tightSAT (f w) = true ↔ L w) ∧
      ∃ t ≤ 2^(365*((f w).length+2)^2), ∃ b,
        TightDecision.machine.FirstHalt (f w) t b ∧ (b = true ↔ L w) := by
  obtain ⟨f,writer,correct⟩ := TightHard.reduction h
  refine ⟨f,writer,ofSpace writer,fun w => ?_⟩
  obtain ⟨t,le,b,halt,answer⟩ := exponential (f w)
  exact ⟨correct w,t,le,b,halt,answer.trans (correct w)⟩

end ATL.Complexity.TightComplete
