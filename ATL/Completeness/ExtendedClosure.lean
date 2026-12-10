import ATL.Completeness.Closure

/-!
Goranko and van Drimmelen, Definition 24. Enlarge the ordinary closure with
all coalitions at next-time heads. Take positive Boolean combinations modulo
tautological equivalence of the resulting formulas.
-/
namespace ATL.NormalForm
variable {Atom : Type} {k : Nat}

private def rows : (n : Nat) → List (Fin n → Bool)
  | 0 => [Fin.elim0]
  | n + 1 => (rows n).flatMap fun tail => [Fin.cases false tail, Fin.cases true tail]

private theorem mem_rows {n : Nat} (f : Fin n → Bool) : f ∈ rows n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨fun i => f i.succ, ih _, ?_⟩
    have split : f = Fin.cases (f 0) (fun i => f i.succ) := funext (Fin.cases rfl (fun _ => rfl))
    cases h : f 0 <;> simp [h] at split <;> simp [split.symm]

private def variants : NormalForm (Fin k) Atom → List (NormalForm (Fin k) Atom)
  | .next false _ φ => (rows k).flatMap fun r =>
      [.next false (fun a => r a = true) φ, .next true (fun a => r a = true) φ]
  | _ => []

/-- The cl⁺ list includes both signs for every coalition on a positive X operand. -/
def generators (x : NormalForm (Fin k) Atom) := x.closure ++ x.closure.flatMap variants

private theorem length_pairs {α β : Type} (xs : List α) (f g : α → β) :
    (xs.flatMap fun a => [f a, g a]).length = xs.length * 2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih, Nat.succ_mul]

private theorem length_rows (n : Nat) : (rows n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rows, length_pairs, ih, Nat.pow_succ]

/-- At most two signed X variants for each of the 2^k coalitions per
ordinary closure entry, in addition to the ordinary entries themselves. -/
theorem generators_length_le (x : NormalForm (Fin k) Atom) :
    x.generators.length ≤ x.closure.length * (1 + 2 ^ k * 2) := by
  have variants_le (y : NormalForm (Fin k) Atom) : (variants y).length ≤ 2 ^ k * 2 := by
    cases y with
    | next b A f =>
      cases b
      · simp only [variants, length_pairs, length_rows, Nat.le_refl]
      · exact Nat.zero_le _
    | _ => exact Nat.zero_le _
  have bound (ys : List (NormalForm (Fin k) Atom)) :
      (ys.flatMap variants).length ≤ ys.length * (2 ^ k * 2) := by
    induction ys with
    | nil => simp
    | cons y ys ih => simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (variants_le y) ih
  simpa [generators, Nat.mul_add] using Nat.add_le_add_left (bound x.closure) x.closure.length

theorem mem_generators (x y : NormalForm (Fin k) Atom) :
    y ∈ x.generators ↔ y ∈ x.closure ∨ ∃ A φ, next false A φ ∈ x.closure ∧
      ∃ (B : Fin k → Prop) (b : Bool), y = next b B φ := by
  classical
  simp only [generators, List.mem_append, List.mem_flatMap]
  apply or_congr_right
  constructor
  · rintro ⟨w, hw, hy⟩
    cases w with
    | next b A φ =>
      cases b
      · obtain ⟨r, _, hy⟩ := List.mem_flatMap.mp hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact ⟨A, φ, hw, _, false, rfl⟩
        · exact ⟨A, φ, hw, _, true, rfl⟩
      · exact False.elim (List.not_mem_nil hy)
    | _ => exact False.elim (List.not_mem_nil hy)
  · rintro ⟨A, φ, hw, B, b, rfl⟩
    refine ⟨next false A φ, hw, List.mem_flatMap.mpr ⟨fun a => decide (B a), mem_rows _, ?_⟩⟩
    cases b <;> simp

/-- Binary positive combinations over the indexed generator occurrences. -/
inductive Positive (n : Nat) where
  | gen (i : Fin n)
  | meet (a b : Positive n)
  | join (a b : Positive n)

namespace Positive

def interpret {n : Nat} (g : Fin n → Formula (Fin k) Atom) : Positive n → Formula (Fin k) Atom
  | .gen i => g i
  | .meet a b => .conj (interpret g a) (interpret g b)
  | .join a b => .disj (interpret g a) (interpret g b)

private def eval {n : Nat} (r : Fin n → Bool) : Positive n → Bool
  | .gen i => r i
  | .meet a b => eval r a && eval r b
  | .join a b => eval r a || eval r b

private theorem eval_agrees {n : Nat} (g : Fin n → Formula (Fin k) Atom)
    (v : Formula (Fin k) Atom → Prop) (r : Fin n → Bool)
    (hr : ∀ i, r i = true ↔ Formula.propEval v (g i)) (e : Positive n) :
    eval r e = true ↔ Formula.propEval v (interpret g e) := by
  classical
  induction e with
  | gen i => exact hr i
  | meet | join => simp_all [eval, interpret, Formula.conj, Formula.propEval]

end Positive

private def generatorFormula (x : NormalForm (Fin k) Atom) (i : Fin x.generators.length) :=
  x.generators[i].toFormula

/-- The ATL formula represented by a positive combination of cl⁺ entries. -/
def interpretCombination (x : NormalForm (Fin k) Atom) (e : Positive x.generators.length) :=
  e.interpret (generatorFormula x)

/-- Propositional equivalence on the *interpreted* combinations. In
particular, Boolean structure inside a generator and repeated occurrences
of modal formulas remain visible to the same propositional evaluation. -/
def combinationSetoid (x : NormalForm (Fin k) Atom) : Setoid (Positive x.generators.length) where
  r e f := ∀ v, Formula.propEval v (interpretCombination x e) ↔ Formula.propEval v (interpretCombination x f)
  iseqv := ⟨fun _ _ => Iff.rfl, fun h v => (h v).symm, fun h k v => (h v).trans (k v)⟩

abbrev ExtendedClosure (x : NormalForm (Fin k) Atom) := Quotient (combinationSetoid x)

/-- Changing representatives of a closure element preserves provable equivalence
in the Hilbert calculus by a propositional tautology. -/
theorem equiv_of_class_eq (x : NormalForm (Fin k) Atom) (base : Atom)
    {e f : Positive x.generators.length}
    (h : Quotient.mk (combinationSetoid x) e = Quotient.mk _ f) :
    Derivable base (.equiv (interpretCombination x e) (interpretCombination x f)) := by
  apply Derivable.taut
  intro v
  have same : Formula.propEval v (interpretCombination x e) ↔
      Formula.propEval v (interpretCombination x f) := Quotient.exact h v
  simp only [Formula.equiv, Formula.conj, Formula.imp, Formula.propEval]
  grind

/-- A finite list covers the extended closure. We enumerate Boolean tables on
the generators and choose an expression only for a table realized by a
positive combination. Distinct tables may give the same quotient element. -/
theorem extendedClosure_finite (x : NormalForm (Fin k) Atom) :
    ∃ representatives : List (ExtendedClosure x), ∀ e, e ∈ representatives := by
  classical
  let n := x.generators.length
  let inputs := rows n
  let table (e : Positive n) (i : Fin inputs.length) := e.eval inputs[i]
  let pick (t : Fin inputs.length → Bool) : Option (ExtendedClosure x) :=
    if h : ∃ e, table e = t then some (Quotient.mk _ (Classical.choose h)) else none
  refine ⟨(rows inputs.length).filterMap pick, ?_⟩
  intro c
  induction c using Quotient.inductionOn with
  | _ e =>
    apply List.mem_filterMap.mpr
    refine ⟨table e, mem_rows _, ?_⟩
    have existsRep : ∃ a, table a = table e := ⟨e, rfl⟩
    simp only [pick, dif_pos existsRep, Option.some.injEq]
    apply Quotient.sound
    intro v
    let r (i : Fin n) := decide (Formula.propEval v (generatorFormula x i))
    have hr (i : Fin n) : r i = true ↔ Formula.propEval v (generatorFormula x i) := by simp [r]
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem (mem_rows r)
    have agree := congrFun (Classical.choose_spec existsRep) ⟨i, hi⟩
    change (Classical.choose existsRep).eval inputs[i] = e.eval inputs[i] at agree
    rw [show inputs[i] = r from eq] at agree
    change Formula.propEval v ((Classical.choose existsRep).interpret _) ↔ Formula.propEval v (e.interpret _)
    rw [← Positive.eval_agrees _ v r hr, ← Positive.eval_agrees _ v r hr, agree]

end ATL.NormalForm
