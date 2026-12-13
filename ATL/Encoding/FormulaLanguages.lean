import ATL.Encoding.FormulaInput
import ATL.Satisfiability.Tight

/-! Decision predicates on arbitrary binary words. The specifications use
existence of a canonical encoding and the original mathematical semantics.
No time bound on parsing, elimination or the reductions is inferred here. -/
namespace ATL.Encoding

/-- Run a Boolean decision only after a complete parse. -/
def onFormula (test : FormulaInput → Bool) (w : Word) : Bool :=
  match decodeFormula w with
  | none => false
  | some x => test x

theorem onFormula_iff (test : FormulaInput → Bool) (w : Word) :
    onFormula test w = true ↔ ∃ x, w = encodeFormula x ∧ test x = true := by
  constructor
  · intro h
    unfold onFormula at h
    split at h
    · contradiction
    · rename_i x read
      exact ⟨x, (decodeFormula_iff ..).mp read, h⟩
  · rintro ⟨x, rfl, h⟩
    simpa only [onFormula, decodeFormula_encode] using h

@[simp] theorem onFormula_encode (test : FormulaInput → Bool) (x : FormulaInput) :
    onFormula test (encodeFormula x) = test x := by
  simp [onFormula]

/-- Fixed and supplied languages require a positive carrier. -/
def FormulaInput.sat (x : FormulaInput) : Bool :=
  decide (0 < x.players) && !TypeElimination.rejects x.tree

theorem FormulaInput.sat_iff (x : FormulaInput) :
    x.sat = true ↔ FiniteSatisfiable x.tree.decode := by
  simp [sat, TypeElimination.finiteSatisfiable_iff]

def suppliedSAT := onFormula FormulaInput.sat

def fixedSAT (k : Nat) := onFormula fun x => decide (x.players = k) && x.sat

def tightSAT := onFormula fun x => x.tree.checkTight

def generalSAT := onFormula fun x => x.tree.checkGeneral

theorem suppliedSAT_iff (w : Word) :
    suppliedSAT w = true ↔ ∃ x, w = encodeFormula x ∧ FiniteSatisfiable x.tree.decode := by
  simp only [suppliedSAT, onFormula_iff, FormulaInput.sat_iff]

theorem fixedSAT_iff (k : Nat) (w : Word) :
    fixedSAT k w = true ↔
      ∃ x, w = encodeFormula x ∧ x.players = k ∧ FiniteSatisfiable x.tree.decode := by
  simp only [fixedSAT, onFormula_iff, Bool.and_eq_true, decide_eq_true_eq, FormulaInput.sat_iff]

theorem tightSAT_iff (w : Word) :
    tightSAT w = true ↔ ∃ x, w = encodeFormula x ∧ x.tree.decode.TightSatisfiable := by
  simp only [tightSAT, onFormula_iff, InputFormula.checkTight_correct]

theorem generalSAT_iff (w : Word) :
    generalSAT w = true ↔ ∃ x, w = encodeFormula x ∧ x.tree.decode.GenerallySatisfiable := by
  simp only [generalSAT, onFormula_iff, InputFormula.checkGeneral_correct]

def FormulaInput.neg (x : FormulaInput) : FormulaInput :=
  ⟨x.players, x.atoms, .neg x.tree⟩

theorem encodeFormula_neg_length (x : FormulaInput) :
    (encodeFormula x.neg).length = (encodeFormula x).length + 3 := by
  simp only [encodeFormula_length, FormulaInput.neg, InputFormula.payloadBits]
  omega

/-- Totalize a transformation by sending a failed parse to a failed parse. -/
def mapFormula (transform : FormulaInput → FormulaInput) (w : Word) : Word :=
  match decodeFormula w with
  | some x => encodeFormula (transform x)
  | none => []

@[simp] theorem mapFormula_encode (transform : FormulaInput → FormulaInput) (x : FormulaInput) :
    mapFormula transform (encodeFormula x) = encodeFormula (transform x) := by
  simp [mapFormula]

/-- Raw negation adds one constructor and retains the signature. A failed
parse maps to the empty word, which itself fails to parse. -/
def negateWord := mapFormula FormulaInput.neg

theorem negateWord_encode (x : FormulaInput) :
    negateWord (encodeFormula x) = encodeFormula x.neg := by
  exact mapFormula_encode ..

theorem finiteValid_iff_neg_unsat (x : FormulaInput) :
    FiniteValid x.tree.decode ↔ ¬ FiniteSatisfiable x.neg.tree.decode := by
  constructor
  · rintro valid ⟨_, S, s, h⟩
    exact h (valid S s)
  · intro unsat q S s
    exact Classical.byContradiction fun h => unsat ⟨q, S, s, h⟩

def fixedWellFormed (k : Nat) := onFormula fun x => decide (0 < k ∧ x.players = k)

/-- The guard is essential, since a failed parse also fails the SAT test. -/
def fixedValid (k : Nat) (w : Word) : Bool :=
  fixedWellFormed k w && !(fixedSAT k (negateWord w))

theorem fixedValid_iff (k : Nat) (w : Word) :
    fixedValid k w = true ↔
      ∃ x, w = encodeFormula x ∧ 0 < k ∧ x.players = k ∧ FiniteValid x.tree.decode := by
  have neg (x : FormulaInput) (eq : x.players = k) :
      fixedSAT k (negateWord (encodeFormula x)) = false ↔ FiniteValid x.tree.decode := by
    rw [finiteValid_iff_neg_unsat, negateWord_encode, fixedSAT, onFormula_encode]
    have same : x.neg.players = k := eq
    simp [same, ← FormulaInput.sat_iff]
  rw [fixedValid, Bool.and_eq_true, fixedWellFormed, onFormula_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨x, rfl, ok⟩, h⟩
    obtain ⟨pos, eq⟩ := of_decide_eq_true ok
    exact ⟨x, rfl, pos, eq, (neg x eq).mp h⟩
  · rintro ⟨x, rfl, pos, eq, h⟩
    exact ⟨⟨x, rfl, decide_eq_true ⟨pos, eq⟩⟩, (neg x eq).mpr h⟩

theorem invalid_rejected (w : Word) (bad : decodeFormula w = none) (k : Nat) :
    suppliedSAT w = false ∧ fixedSAT k w = false ∧ tightSAT w = false ∧
      generalSAT w = false ∧ fixedValid k w = false := by
  simp [fixedValid, fixedWellFormed, suppliedSAT, fixedSAT, generalSAT, tightSAT, onFormula, bad]

/-- The existing one-player CTL reduction now lands in a language of words. -/
theorem fixedSAT_ctl {p : Nat} (f : CTL.Formula (Fin p)) :
    fixedSAT 1 (encodeFormula ⟨1, p, f.toInput⟩) = true ↔ CTL.FiniteSatisfiable f := by
  rw [fixedSAT, onFormula_encode, Bool.and_eq_true, decide_eq_true_eq,
    FormulaInput.sat_iff, ← CTL.Formula.finiteSatisfiable_toInput]
  exact and_iff_right rfl

end ATL.Encoding
