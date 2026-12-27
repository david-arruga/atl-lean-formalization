import ATL.Satisfiability.SingleVocabulary
import ATL.Complexity.BlockEndpoint
import ATL.Complexity.BlockPrimitiveReduction

/-! Inspect the actual codomain of the SAT-022 reduction. Here the
binary tree uses the project's Boolean abbreviations. Its semantic
test expands them in the countable vocabulary on arbitrary menus. -/
namespace ATL.Complexity.SingleLanguage
open Encoding Block.Paper SingleArena BlockWriter
variable {k p : Nat}

def language (pos : 0 < k) (w : Word) : Prop :=
  ∃ f : InputFormula k 1, decodeFormula w = some ⟨k,1,f⟩ ∧ printed pos (raise f.decode)

theorem agrees (pos : 0 < k) : language pos = Marker.Single.language k := by
  rw [← singleton_eq pos]
  funext w
  simp only [language,BlockWriter.singleton,decodeFormula_iff,printed_iff,raise_sat]

theorem complete (pos : 0 < k) :
    InEXPTIME (language pos) ∧ HardWriter.Hard (language pos) := by
  rw [agrees]
  exact Marker.Single.complete pos

theorem decoded (pos : 0 < k) {L : Language} (h : InEXPTIME L) :
    ∃ n a, ∃ T : Transducer n a, ∃ j : Nat, ∀ w,
      ∃ t ≤ (w.length+2)^j, T.FirstHalt w t ∧
        ∃ f : InputFormula k 1,
          T.output w t = encodeFormula ⟨k,1,f⟩ ∧
          decodeFormula (T.output w t) = some ⟨k,1,f⟩ ∧
          (∀ i, ¬ f.decode.support i) ∧ (printed pos (raise f.decode) ↔ L w) := by
  simp only [printed_iff,raise_sat]
  exact decodedRun pos h

theorem preserves (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    printed pos (raise (Primitive.tree f).decode) ↔ printed pos f := by
  rw [printed_iff,printed_iff,Primitive.paper]

end ATL.Complexity.SingleLanguage
