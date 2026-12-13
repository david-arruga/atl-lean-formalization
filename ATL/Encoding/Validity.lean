import ATL.Encoding.SignatureWords

/-! Negation as a total transformation between fixed-player languages.
For a positive fixed signature, a tautology repairs failed parses and
wrong signatures in both directions. -/
namespace ATL.Encoding

theorem fixedWellFormed_iff (k : Nat) (w : Word) :
    fixedWellFormed k w = true ↔ ∃ x, w = encodeFormula x ∧ 0 < k ∧ x.players = k := by
  simp only [fixedWellFormed, onFormula_iff, decide_eq_true_eq]

theorem fixedValid_encode (k : Nat) (x : FormulaInput) :
    fixedValid k (encodeFormula x) = true ↔ 0 < k ∧ x.players = k ∧ FiniteValid x.tree.decode := by
  rw [fixedValid_iff]
  constructor
  · rintro ⟨y, eq, h⟩
    have same := congrArg decodeFormula eq
    simp only [decodeFormula_encode, Option.some.injEq] at same
    exact same.symm ▸ h
  · exact fun h => ⟨x, rfl, h⟩

private theorem fixedSAT_encode (k : Nat) (x : FormulaInput) :
    fixedSAT k (encodeFormula x) = true ↔ x.players = k ∧ FiniteSatisfiable x.tree.decode := by
  rw [fixedSAT, onFormula_encode, Bool.and_eq_true, decide_eq_true_eq, FormulaInput.sat_iff]

private theorem valid_neg_iff (x : FormulaInput) :
    FiniteValid x.neg.tree.decode ↔ ¬ FiniteSatisfiable x.tree.decode := by
  constructor
  · rintro valid ⟨_, S, s, h⟩
    exact valid S s h
  · intro noModel q S s h
    exact noModel ⟨q, S, s, h⟩

/-- A fixed valid and satisfiable output for a malformed source word. -/
def truthInput (k : Nat) : FormulaInput :=
  ⟨k, 1, .disj (.atom 0) (.neg (.atom 0))⟩

private theorem truth_valid (k : Nat) : FiniteValid (truthInput k).tree.decode :=
  fun S s => S.toModel.satisfies_truth (0 : Fin 1) s

private theorem truth_sat {k : Nat} (pos : 0 < k) :
    FiniteSatisfiable (truthInput k).tree.decode := by
  let M : Model (Fin k) Unit (Fin 1) :=
    { Action := fun _ _ => Unit, actionNonempty := fun _ _ => ⟨()⟩,
      next := fun _ _ => (), label := fun _ _ => False }
  exact finiteSatisfiable_of_satisfies pos 0 M (M.satisfies_truth 0 ())

/-- The transformation parses once. Its replacement output is independent
of the source length. The correctness results require a positive k. -/
def negateOrTruth (k : Nat) (w : Word) : Word :=
  match decodeFormula w with
  | some x => if x.players = k then encodeFormula x.neg else encodeFormula (truthInput k)
  | none => encodeFormula (truthInput k)

private theorem repair_spec (k : Nat) (w : Word) :
    (∃ x, w = encodeFormula x ∧ x.players = k ∧
      negateOrTruth k w = encodeFormula x.neg) ∨
    (fixedSAT k w = false ∧ fixedValid k w = false ∧
      negateOrTruth k w = encodeFormula (truthInput k)) := by
  cases h : decodeFormula w with
  | none =>
    right
    simp [negateOrTruth, fixedSAT, fixedValid, fixedWellFormed, onFormula, h]
  | some x =>
    by_cases eq : x.players = k
    · exact .inl ⟨x, (decodeFormula_iff ..).mp h, eq, by simp [negateOrTruth, h, eq]⟩
    · right
      simp [negateOrTruth, fixedSAT, fixedValid, fixedWellFormed, onFormula, h, eq]

/-- Every output has the requested signature and a valid parse. -/
theorem negateOrTruth_wellFormed {k : Nat} (pos : 0 < k) (w : Word) :
    fixedWellFormed k (negateOrTruth k w) = true := by
  rw [fixedWellFormed_iff]
  rcases repair_spec k w with ⟨x, _, eq, out⟩ | ⟨_, _, out⟩
  · exact ⟨x.neg, out, pos, eq⟩
  · exact ⟨truthInput k, out, pos, rfl⟩

/-- Membership in the complement of SAT transfers to validity on all words. -/
theorem not_fixedSAT_eq_fixedValid {k : Nat} (pos : 0 < k) (w : Word) :
    (!fixedSAT k w) = fixedValid k (negateOrTruth k w) := by
  rcases repair_spec k w with ⟨x, rfl, eq, out⟩ | ⟨sat, _, out⟩
  · rw [out]
    apply Bool.eq_iff_iff.mpr
    rw [fixedValid_encode, valid_neg_iff]
    have same : x.neg.players = k := eq
    simp [pos, same, ← FormulaInput.sat_iff, fixedSAT, eq]
  · rw [out, sat, (fixedValid_encode ..).mpr ⟨pos, rfl, truth_valid k⟩]
    rfl

/-- Validity transfers to the complement of SAT with the same writer. -/
theorem fixedValid_eq_not_fixedSAT {k : Nat} (pos : 0 < k) (w : Word) :
    fixedValid k w = !fixedSAT k (negateOrTruth k w) := by
  rcases repair_spec k w with ⟨x, rfl, eq, out⟩ | ⟨_, valid, out⟩
  · rw [out, fixedValid, fixedWellFormed, onFormula_encode, negateWord_encode]
    simp [eq, pos]
  · rw [out, valid, (fixedSAT_encode k (truthInput k)).mpr ⟨rfl, truth_sat pos⟩]
    rfl

theorem negateOrTruth_length (k : Nat) (w : Word) :
    (negateOrTruth k w).length ≤ max (w.length + 3) (k + 17) := by
  rcases repair_spec k w with ⟨x, rfl, _, out⟩ | ⟨_, _, out⟩
  · rw [out, encodeFormula_neg_length]
    exact Nat.le_max_left ..
  · rw [out, encodeFormula_length]
    change k + 1 + (1 + 1) + 14 ≤ _
    exact Nat.le_max_right ..

end ATL.Encoding
