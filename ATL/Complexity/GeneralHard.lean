import ATL.Complexity.FixedComplete

/-! No player occurs in the masks of the generated formula. The original
one-player carrier already supplies an outsider. -/
namespace ATL.Complexity.GeneralHard
open Encoding FixedMask HardWriter

def language : Language := fun w => generalSAT w = true

theorem correct {n a : Nat} (M : Machine n a) (k : Nat) (w : Word) :
    language (FixedMask.target 1 M k w) ↔
      CTL.FiniteSatisfiable (HardReduction.encode M w ((w.length+2)^k)) := by
  let f := HardReduction.encode M w ((w.length+2)^k)
  have e := empty f
  have shift := Formula.general_iff_strict (f := (widen 1 f).decode) (i := id)
    (fun _ _ _ _ h => h) ⟨0,fun x hx => (e x hx).elim⟩
  rw [Formula.renamePlayers_id] at shift
  rw [language,FixedMask.target,generalSAT,onFormula_encode,InputFormula.checkGeneral_correct]
  exact shift.trans (transfer (by decide : 0 < 1) f (HardFragment.fragment ..))

theorem reduction {L : Language} (h : InEXPTIME L) : LogSpaceReduces L language := by
  obtain ⟨k,n,a,M,hm⟩ := HardReduction.semantic h
  exact ⟨FixedMask.target 1 M k,FixedWriter.writer 1 M k,fun w => (correct ..).trans (hm w)⟩

theorem hard : Hard language := by
  intro L h
  obtain ⟨f,writer,correct⟩ := reduction h
  exact ⟨f,ofSpace writer,correct⟩

end ATL.Complexity.GeneralHard
