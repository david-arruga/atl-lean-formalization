import ATL.Complexity.FlatEliminate

/-! Completeness statements with the exact two grammars. The original problem uses the established finite tight semantics. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

def originalLanguage (w : Word) :=
  ∃ x, decodeFormula w = some x ∧ flat false x.tree ∧ x.tree.decode.TightSatisfiable

def paperLanguage (w : Word) :=
  ∃ x, decodeFormula w = some x ∧ paper (ATSWide.read x.tree) ∧ paperTight (ATSWide.read x.tree)

theorem originalComplete : InSigma3P originalLanguage ∧
    ∀ L, InSigma3P L → HardWriter.Reduces L originalLanguage := by
  rw [show originalLanguage = language false by
    funext w; simp only [originalLanguage,language,tight_original]]
  exact complete false

theorem paperComplete : InSigma3P paperLanguage ∧
    ∀ L, InSigma3P L → HardWriter.Reduces L paperLanguage := by
  rw [show paperLanguage = language true from funext fun _ => propext (decoded _).symm]
  exact complete true

end ATL.Complexity.FlatSAT.Temporal
