import ATL.Complexity.BlockPrimitiveWriter

/-! A timed embedding for the primitive source grammar. The output
uses the usual Boolean abbreviations. Expanding them by Paper.raise
returns the implication and falsity grammar with just one letter. -/
namespace ATL.Complexity.BlockWriter.Primitive
open Encoding ATL.Block.Paper
variable {k p : Nat}

noncomputable def inputWord (f : Expr (Fin k) (Fin p)) := encodeFormula ⟨k,p+1,wire f⟩
noncomputable def tree (f : Expr (Fin k) (Fin p)) := Block.Input.out (expand (wire f))
noncomputable def outputWord (f : Expr (Fin k) (Fin p)) := encodeFormula ⟨k,1,tree f⟩

theorem sat (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    FiniteSatisfiable (tree f).decode ↔ Sat pos f :=
  (Block.Input.correct _).trans (wire_sat pos f)

theorem paper (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    Sat pos (raise (tree f).decode) ↔ Sat pos f :=
  (raise_sat pos _).trans ((Block.finite pos _).trans (sat pos f))

theorem correct (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    Marker.Single.language k (outputWord f) ↔ Sat pos f := by
  rw [outputWord,Marker.Single.language,Marker.Single.headers,canonical]
  exact (and_iff_right ⟨rfl,rfl⟩).trans (sat pos f)

/-- A single transition table and clock for all numbered signatures.
The polynomial measures the compact source before Boolean expansion. -/
theorem embedding :
    ∃ n a, ∃ T : Transducer n a, ∃ d : Nat, ∀ {r b : Nat} (pos : 0 < r)
      (f : Expr (Fin r) (Fin b)), ∃ t ≤ ((inputWord f).length+2)^d,
        T.FirstHalt (inputWord f) t ∧ T.output (inputWord f) t = outputWord f ∧
        (Marker.Single.language r (T.output (inputWord f) t) ↔ Sat pos f) := by
  obtain ⟨n,a,T,d,h⟩ := timed
  refine ⟨n,a,T,d,fun pos f => ?_⟩
  obtain ⟨t,le,halt,out⟩ := h (inputWord f)
  have e : T.output (inputWord f) t = outputWord f := out.trans (onTree (wire f) pos)
  exact ⟨t,le,halt,e,by rw [e]; exact correct pos f⟩

end ATL.Complexity.BlockWriter.Primitive
