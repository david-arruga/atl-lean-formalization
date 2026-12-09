import ATL.Completeness.Successors

/-! Locally consistent simple trees, Goranko–van Drimmelen, Lemma 33.
The root label is a finite list in normal form. Children are indexed by
complete profiles in the root arena, one per element of (Fin n → Fin k). -/
namespace ATL.OneStep

open NormalForm
variable {n : Nat} {Atom : Type}

private noncomputable def posOf (x : NormalForm (Fin n) Atom) : Option (Request n Atom) := by
  classical
  exact match x with
    | .next false A φ => some (A, φ)
    | .next true A φ => if ∀ a, A a then some (fun _ => False, φ.dual) else none
    | _ => none

private noncomputable def negOf (x : NormalForm (Fin n) Atom) : Option (Request n Atom) := by
  classical
  exact match x with
    | .next true A φ => if ∀ a, A a then none else some (A, φ)
    | _ => none

/-- Count the positive and negative next-time obligations at the heads of
the entries, without descending into their targets. -/
def nextCount : List (NormalForm (Fin n) Atom) → Nat
  | [] => 0
  | .next .. :: xs => nextCount xs + 1
  | _ :: xs => nextCount xs

private theorem table_size (xs : List (NormalForm (Fin n) Atom)) :
    (xs.filterMap posOf).length + (xs.filterMap negOf).length = nextCount xs := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | next b A φ =>
      cases b <;> by_cases h : ∀ a, A a <;>
        simp [List.filterMap, posOf, negOf, nextCount, h] <;> omega
    | _ => simpa [List.filterMap, posOf, negOf, nextCount] using ih

private theorem pos_entails (p : Atom) {xs : List (NormalForm (Fin n) Atom)}
    {c : Request n Atom} (hc : c ∈ xs.filterMap posOf) :
    Derivable p (.imp (labelFormula p xs) (.next c.1 c.2.toFormula)) := by
  classical
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
  cases x with
  | next b A φ =>
    cases b with
    | false =>
      simp only [posOf, Option.some.injEq] at e
      subst c
      exact entails_member p hx
    | true =>
      by_cases h : ∀ a, A a
      · simp only [posOf, if_pos h, Option.some.injEq] at e
        subst c
        have eq : A = fun _ => True := funext fun a => propext ⟨fun _ => trivial, fun _ => h a⟩
        subst A
        have d : Derivable p (.imp (labelFormula p xs) (.neg (.next (fun _ => True) φ.toFormula))) :=
          entails_member p hx
        apply Derivable.of_two_prop_consequences p d (grand_negative_to_empty p φ)
        intro v
        simp only [Formula.imp, Formula.propEval]
        grind
      · simp [posOf, h] at e
  | _ => simp [posOf] at e

private theorem neg_entails (p : Atom) {xs : List (NormalForm (Fin n) Atom)}
    {c : Request n Atom} (hc : c ∈ xs.filterMap negOf) :
    Derivable p (.imp (labelFormula p xs) (.neg (.next c.1 c.2.toFormula))) := by
  classical
  obtain ⟨x, hx, e⟩ := List.mem_filterMap.mp hc
  cases x with
  | next b A φ =>
    cases b with
    | false => simp [negOf] at e
    | true =>
      by_cases h : ∀ a, A a
      · simp [negOf, h] at e
      · simp only [negOf, if_neg h, Option.some.injEq] at e
        subst c
        exact entails_member p hx
  | _ => simp [negOf] at e

/-- Every consistent root has a locally consistent one-step extension at
any positive move bound covering its next-time obligations. Passing a list
without duplicates gives the finite-set counting convention of Lemma 33. -/
theorem locally_consistent_tree (p : Atom) (root : List (NormalForm (Fin n) Atom))
    (consistent : Consistent p (labelFormula p root)) (k : Nat) (hk : 0 < k)
    (bound : nextCount root ≤ k) :
    ∃ labels : (Fin n → Fin k) → List (NormalForm (Fin n) Atom),
      (∀ j, Consistent p (labelFormula p (labels j))) ∧
      LocalConditions (MoveTable.game n k hk) none (· ∈ root) (fun j φ => φ ∈ labels j) := by
  classical
  let pos := root.filterMap posOf
  let neg := root.filterMap negOf
  have room : pos.length + neg.length ≤ k := by simpa only [pos, neg, table_size] using bound
  refine ⟨child pos neg, child_consistent p consistent pos neg (fun _ => pos_entails p)
    (fun _ => neg_entails p), ?_⟩
  constructor
  · intro A φ h
    exact positive_child pos neg room (List.mem_filterMap.mpr ⟨_, h, rfl⟩)
  · intro B φ h move
    by_cases full : ∀ a, B a
    · have req : (fun _ => False, φ.dual) ∈ pos :=
        List.mem_filterMap.mpr ⟨_, h, by simp [posOf, full]⟩
      obtain ⟨_, win⟩ := positive_child pos neg room req
      obtain ⟨j, hj⟩ := (MoveTable.game n k hk).exists_completion B none move
      exact ⟨j, hj, win j fun _ absurd => absurd.elim⟩
    · have out : ∃ a, ¬ B a := Classical.not_forall.mp full
      exact negative_child pos neg room (List.mem_filterMap.mpr ⟨_, h, by simp [negOf, full]⟩) out move

end ATL.OneStep
