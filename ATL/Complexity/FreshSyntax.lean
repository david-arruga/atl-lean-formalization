import ATL.Complexity.FreshLoop
import ATL.Complexity.ValidSyntax

/-! The new header is positive even for a zero-width source. A stream
that is lexically sound may still be a malformed prefix tree. -/
namespace ATL.Complexity.FreshSyntax
open Encoding Block Instructions OpPositions TreeScan FreshStream FreshCode ValidTag
variable {k p : Nat} {w : Word}

theorem body {x : FormulaInput} (e : field k p w = encodeFormula x) :
    ∃ f : InputFormula k p, w = putTree f [] := by
  obtain ⟨rfl,rfl⟩ := ValidSyntax.headers e
  have q := congrArg readHeader e
  simp only [field,encodeFormula,putFormula,readHeader_putHeader,Option.some.injEq,Prod.mk.injEq] at q
  have u := congrArg readHeader q.2
  rw [readHeader_putHeader,readHeader_putHeader] at u
  exact ⟨x.tree,(Prod.mk.inj (Option.some.inj u)).2⟩

theorem bad (h : Bad k p w) : generalSAT (field k p w) = false := by
  apply (invalid_rejected _ _ 0).2.2.2.1
  rw [decodeFormula_none_iff]
  rintro ⟨x,e⟩
  obtain ⟨f,t⟩ := body e
  exact excludes h f t

theorem transfer (os : List (Op k p)) :
    generalSAT (field k p (bits os)) = suppliedSAT (field (k+1) p (bits (os.map wide))) := by
  by_cases h : ∃ f : InputFormula k p, bits os = putTree f []
  · obtain ⟨f,e⟩ := h
    rw [canonical f e,e,generalSAT_transfer]
    change suppliedSAT (mapFormula FormulaInput.general (encodeFormula ⟨k,p,f⟩)) = _
    rw [mapFormula_encode]
    rfl
  · have no : decodeFormula (field k p (bits os)) = none :=
      (decodeFormula_none_iff _).mpr (by rintro ⟨x,e⟩; exact h (body e))
    have no' : decodeFormula (field (k+1) p (bits (os.map wide))) = none := by
      rw [decodeFormula_none_iff]
      rintro ⟨x,e⟩
      obtain ⟨f,t⟩ := body e
      have valid : Forest (k+1) p 1 (bits (os.map wide)) := t.symm ▸ Forest.cons f .nil
      have orig := reflect os 1 valid
      apply h
      generalize bits os = r at orig ⊢
      cases orig with
      | cons g tail => cases tail; exact ⟨g,rfl⟩
    simp [generalSAT,suppliedSAT,onFormula,no,no']

theorem length (os : List (Op k p)) : (bits (os.map wide)).length ≤ 2*(bits os).length := by
  induction os with
  | nil => simp [OpPositions.bits]
  | cons o os ih =>
    change (put (wide o) (bits (os.map wide))).length ≤ 2*(put o (bits os)).length
    rw [OpPositions.append,OpPositions.append o,List.length_append,List.length_append]
    have := width o
    have := size o
    omega

end ATL.Complexity.FreshSyntax
