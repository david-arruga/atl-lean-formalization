import ATL.Complexity.TightWriter
import ATL.Complexity.GeneralHard

/-! Direct hardness results with and without the option of extra players.
The upper bounds for the two decision problems are separate obligations. -/
namespace ATL.Complexity.TightHard
open Encoding HardWriter TightTarget

theorem reduction {L : Language} (h : InEXPTIME L) : LogSpaceReduces L language := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h
  exact ⟨TightTarget.target M k,TightWriter.writer M k,fun w => (correct ..).trans (hm w)⟩

theorem hard : Hard language := by
  intro L h
  obtain ⟨f,writer,correct⟩ := reduction h
  exact ⟨f,ofSpace writer,correct⟩

theorem both : Hard (fun w => tightSAT w = true) ∧ Hard (fun w => generalSAT w = true) :=
  ⟨hard,GeneralHard.hard⟩

end ATL.Complexity.TightHard
