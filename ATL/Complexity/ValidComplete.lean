import ATL.Complexity.ValidWriter

/-! EXPTIME-completeness of finite validity for every fixed positive
player count. The source complement is taken before the SAT reduction. -/
namespace ATL.Complexity.ValidComplete
open Encoding ValidSyntax HardWriter
variable {r : Nat}

theorem reduction (pos : 0 < r) {L : Language} (h : InEXPTIME L) :
    LogSpaceReduces L (language r) := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h.complement_closed
  refine ⟨ValidTarget.target r M k,ValidWriter.writer r M k,fun w => ?_⟩
  rw [ValidTarget.correct pos,hm w,complement,Classical.not_not]

theorem hard (pos : 0 < r) : Hard (language r) := by
  intro L h
  obtain ⟨f,writer,correct⟩ := reduction pos h
  exact ⟨f,ofSpace writer,correct⟩

theorem complete (pos : 0 < r) :
    InEXPTIME (fun w => fixedValid r w = true) ∧ Hard (fun w => fixedValid r w = true) :=
  ⟨ValidDecision.membership r,hard pos⟩

theorem pipeline (pos : 0 < r) {L : Language} (h : InEXPTIME L) :
    ∃ f, LogSpaceMap f ∧ Timed f ∧ ∀ w, (fixedValid r (f w) = true ↔ L w) ∧
      ∃ t ≤ ValidClock.cost r (f w).length, ∃ b,
        (ValidDecision.machine r).FirstHalt (f w) t b ∧ (b = true ↔ L w) := by
  obtain ⟨f,writer,correct⟩ := reduction pos h
  refine ⟨f,writer,ofSpace writer,fun w => ?_⟩
  obtain ⟨t,le,b,halt,answer⟩ := ValidDecision.decision r (f w)
  exact ⟨correct w,t,le,b,halt,answer.trans (correct w)⟩

end ATL.Complexity.ValidComplete
