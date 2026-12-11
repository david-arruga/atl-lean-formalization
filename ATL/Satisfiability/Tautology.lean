import ATL.Satisfiability.Input

namespace ATL.InputFormula
variable {k p : Nat}

/-- Propositional letters of the Boolean skeleton include entire modal subformulas. -/
private def letters : InputFormula k p → List (InputFormula k p)
  | .neg f => letters f
  | .disj f g => letters f ++ letters g
  | f => [f]

private def evalRow (row : List (InputFormula k p)) : InputFormula k p → Bool
  | .neg f => !(evalRow row f)
  | .disj f g => evalRow row f || evalRow row g
  | f => decide (f ∈ row)

private def subsets : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := subsets xs
    rest ++ rest.map (x :: ·)

private theorem filter_mem (xs : List α) (test : α → Bool) :
    xs.filter test ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    cases h : test x <;> simp [h, subsets, ih]

/-- Test the TAUT axiom side condition on every assignment to its distinct letters. -/
def isTautology (f : InputFormula k p) : Bool :=
  (subsets (letters f).eraseDups).all fun row => evalRow row f

private theorem agrees (row : List (InputFormula k p)) (v : Formula (Fin k) (Fin p) → Prop)
    (f : InputFormula k p) (h : ∀ a ∈ letters f, a ∈ row ↔ v a.decode) :
    evalRow row f = true ↔ Formula.propEval v f.decode := by
  induction f with
  | neg a ih =>
    simpa [evalRow, decode, Formula.propEval, ← ih h]
  | disj a b ih jh =>
    have l := ih (fun x hx => h x (List.mem_append_left _ hx))
    have r := jh (fun x hx => h x (List.mem_append_right _ hx))
    simpa only [evalRow, decode, Formula.propEval, Bool.or_eq_true] using or_congr l r
  | atom a =>
    have leaf := h (.atom a) (by simp [letters])
    simpa [evalRow, decode, Formula.propEval] using leaf
  | next c a _ =>
    have leaf := h (.next c a) (by simp [letters])
    simpa [evalRow, decode, Formula.propEval] using leaf
  | always c a _ =>
    have leaf := h (.always c a) (by simp [letters])
    simpa [evalRow, decode, Formula.propEval] using leaf
  | «until» c a b _ _ =>
    have leaf := h (.until c a b) (by simp [letters])
    simpa [evalRow, decode, Formula.propEval] using leaf

theorem isTautology_correct (f : InputFormula k p) :
    f.isTautology = true ↔ ∀ v, Formula.propEval v f.decode := by
  classical
  unfold isTautology
  rw [List.all_eq_true]
  constructor
  · intro rows v
    let test (a : InputFormula k p) := decide (v a.decode)
    let xs := (letters f).eraseDups
    apply (agrees (xs.filter test) v f ?_).mp (rows _ (filter_mem xs test))
    intro a ha
    simp [xs, test, ha]
  · intro valid row _
    let v (g : Formula (Fin k) (Fin p)) := ∃ a ∈ row, a.decode = g
    apply (agrees row v f ?_).mpr (valid v)
    intro a _
    exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨b,hb,eq⟩ => decode_inj eq ▸ hb⟩

theorem derivable_of_isTautology (base : Fin p) (f : InputFormula k p)
    (h : f.isTautology = true) : Derivable base f.decode :=
  .taut _ ((isTautology_correct f).mp h)

/-- Repeated modal letters get the same value. Different coalitions may get different values. -/
example :
    let a : InputFormula 1 1 := .atom 0
    let x := InputFormula.next #v[true] a
    let y := InputFormula.next #v[false] a
    (disj x (.neg x)).isTautology = true ∧ (disj x (.neg y)).isTautology = false := by decide

end ATL.InputFormula
