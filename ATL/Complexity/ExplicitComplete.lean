import ATL.Complexity.FullDecision
import ATL.Complexity.ChallengeBlock

/-! P-completeness of the explicit binary language under deterministic
log-space many-one reductions. Both halves concern exactly the same set
of words. Invalid words lie outside it. -/
namespace ATL.Complexity.ExplicitComplete
open Encoding

def language (w : Word) : Prop :=
  ∃ x, w = encodeGame x ∧ x.game.toModel.Satisfies x.formula.decode x.start

theorem same : language = (fun w => modelCheck w = true) :=
  funext fun w => propext (modelCheck_iff w).symm

theorem membership : InP language := by
  rw [same]
  exact FullDecision.membership

theorem hard : PHard language := by
  rw [same]
  exact ChallengeBlock.hard.2

theorem complete : InP language ∧ PHard language := ⟨membership,hard⟩

theorem reduction (L : Language) (h : InP L) :
    ∃ f, LogSpaceMap f ∧ ∀ w, (modelCheck (f w) = true ↔ L w) ∧
      ∃ d ≤ 163434*((f w).length+2)^6, ∃ b,
        FullDecision.machine.FirstHalt (f w) d b ∧ (b = true ↔ L w) := by
  obtain ⟨f,map,eq⟩ := hard L h
  refine ⟨f,map,fun w => ?_⟩
  obtain ⟨d,l,b,p,e⟩ := FullDecision.decides (f w)
  exact ⟨(modelCheck_iff _).trans (eq w),d,l,b,p,e.trans (eq w)⟩

end ATL.Complexity.ExplicitComplete
