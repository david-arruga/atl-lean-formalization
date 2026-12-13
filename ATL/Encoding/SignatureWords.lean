import ATL.Encoding.FormulaLanguages

/-! Transfers to supplied-signature SAT on all binary words. These are
semantic and output-length theorems. They do not measure writer time. -/

namespace ATL.InputFormula
variable {k p : Nat}

/-- Each strategic occurrence has exactly one mask. -/
def maskCount : InputFormula k p → Nat
  | .atom _ => 0
  | .neg f => f.maskCount
  | .disj f g => f.maskCount + g.maskCount
  | .next _ f | .always _ f => f.maskCount + 1
  | .until _ f g => f.maskCount + g.maskCount + 1

theorem maskCount_le_nodes (f : InputFormula k p) :
    f.maskCount ≤ f.decode.nodeCount := by
  induction f <;> simp only [decode, Formula.nodeCount, maskCount] <;> omega

theorem withOutsider_payload (f : InputFormula k p) (width : Nat) :
    f.withOutsider.payloadBits width = f.payloadBits width + f.maskCount := by
  induction f <;> simp only [withOutsider, payloadBits, maskCount] <;> omega

end ATL.InputFormula

namespace ATL.Encoding

def FormulaInput.tight (x : FormulaInput) : FormulaInput :=
  ⟨x.tree.namedPlayers.length, x.atoms, x.tree.compact⟩

def FormulaInput.general (x : FormulaInput) : FormulaInput :=
  ⟨x.players + 1, x.atoms, x.tree.withOutsider⟩

theorem encodeFormula_tight_le (x : FormulaInput) :
    (encodeFormula x.tight).length ≤ (encodeFormula x).length := by
  simp only [encodeFormula_length, FormulaInput.tight]
  have := x.tree.namedPlayers_length_le
  have := x.tree.compact_payload_le (indexWidth x.atoms)
  omega

/-- One new header bit and one new bit in each coalition mask. -/
theorem encodeFormula_general_length (x : FormulaInput) :
    (encodeFormula x.general).length =
      (encodeFormula x).length + 1 + x.tree.maskCount := by
  simp only [encodeFormula_length, FormulaInput.general, InputFormula.withOutsider_payload]
  omega

/-- On a zero-width compact carrier the supplied test rejects before
elimination, which is exactly the empty-support policy for tight SAT. -/
theorem tightSAT_transfer (w : Word) :
    tightSAT w = suppliedSAT (mapFormula FormulaInput.tight w) := by
  cases h : decodeFormula w with
  | none =>
    have bad : decodeFormula [] = none := rfl
    simp [tightSAT, suppliedSAT, onFormula, mapFormula, h, bad]
  | some x =>
    rw [(decodeFormula_iff ..).mp h, tightSAT, suppliedSAT, mapFormula_encode,
      onFormula_encode, onFormula_encode]
    apply Bool.eq_iff_iff.mpr
    rw [FormulaInput.sat_iff, InputFormula.checkTight_correct]
    exact x.tree.compact_iff.symm

theorem generalSAT_transfer (w : Word) :
    generalSAT w = suppliedSAT (mapFormula FormulaInput.general w) := by
  cases h : decodeFormula w with
  | none =>
    have bad : decodeFormula [] = none := rfl
    simp [generalSAT, suppliedSAT, onFormula, mapFormula, h, bad]
  | some x =>
    rw [(decodeFormula_iff ..).mp h, generalSAT, suppliedSAT, mapFormula_encode,
      onFormula_encode, onFormula_encode]
    apply Bool.eq_iff_iff.mpr
    rw [FormulaInput.sat_iff, InputFormula.checkGeneral_correct]
    change _ ↔ FiniteSatisfiable x.tree.withOutsider.decode
    rw [InputFormula.decode_withOutsider, Formula.general_iff_one_more]

/-- These inequalities also cover malformed words. -/
theorem mapFormula_lengths (w : Word) :
    (mapFormula FormulaInput.tight w).length ≤ w.length ∧
    (mapFormula FormulaInput.general w).length ≤ 2 * w.length ∧
    (negateWord w).length ≤ w.length + 3 := by
  cases h : decodeFormula w with
  | none => simp [negateWord, mapFormula, h]
  | some x =>
    rw [(decodeFormula_iff ..).mp h, mapFormula_encode, mapFormula_encode,
      negateWord_encode, encodeFormula_neg_length, encodeFormula_general_length]
    refine ⟨encodeFormula_tight_le x, ?_, Nat.le_refl _⟩
    rw [encodeFormula_length]
    have := nodes_le_payload x.tree (indexWidth x.atoms)
    have := x.tree.maskCount_le_nodes
    omega

end ATL.Encoding
