import ATL.Complexity.GeneralDecision

/-! General satisfiability on finite CGSs allows unnamed players.
The source namespace may be empty. Every witness has a positive carrier. -/
namespace ATL.Complexity.GeneralComplete
open Encoding HardWriter

theorem complete :
    InEXPTIME (fun w => generalSAT w = true) ∧ Hard (fun w => generalSAT w = true) :=
  ⟨GeneralDecision.membership,GeneralHard.hard⟩

theorem exponential :
    GeneralDecision.machine.DecidesWithin GeneralHard.language (fun n => 2^(1467*(n+2)^2)) :=
  GeneralDecision.decision.mono FreshClock.bound

theorem pipeline {L : Language} (h : InEXPTIME L) :
    ∃ f, LogSpaceMap f ∧ Timed f ∧ ∀ w, (generalSAT (f w) = true ↔ L w) ∧
      ∃ t ≤ 2^(1467*((f w).length+2)^2), ∃ b,
        GeneralDecision.machine.FirstHalt (f w) t b ∧ (b = true ↔ L w) := by
  obtain ⟨f,writer,correct⟩ := GeneralHard.reduction h
  refine ⟨f,writer,ofSpace writer,fun w => ?_⟩
  obtain ⟨t,le,b,halt,answer⟩ := exponential (f w)
  exact ⟨correct w,t,le,b,halt,answer.trans (correct w)⟩

end ATL.Complexity.GeneralComplete
