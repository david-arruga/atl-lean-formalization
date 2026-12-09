import ATL.Completeness.FiniteTree

/-! Goranko and van Drimmelen, Definition 34, on finite labelled trees.
A path ends at a leaf. Strong until must attain its target on that path. -/
namespace ATL.LabelledTree
variable {J L : Type}

/-- Strong until on a path of labels, including the present label. -/
def UntilOn (guard goal : L → Prop) : List L → Prop
  | [] => False
  | s :: tail => goal s ∨ (guard s ∧ UntilOn guard goal tail)

/-- The prefix consists exactly of the positions strictly before the witness. -/
theorem untilOn_iff_prefix (guard goal : L → Prop) (path : List L) :
    UntilOn guard goal path ↔ ∃ pre s post, path = pre ++ s :: post ∧
      goal s ∧ ∀ z ∈ pre, guard z := by
  induction path with
  | nil =>
    constructor
    · exact False.elim
    · rintro ⟨pre, s, post, eq, _⟩
      cases pre <;> cases eq
  | cons a tail ih =>
    constructor
    · rintro (now | ⟨ha, later⟩)
      · exact ⟨[], a, tail, rfl, now, by simp⟩
      · obtain ⟨pre, s, post, eq, hs, hp⟩ := ih.mp later
        exact ⟨a :: pre, s, post, congrArg (a :: ·) eq, hs, by simpa using And.intro ha hp⟩
    · rintro ⟨pre, s, post, eq, hs, hp⟩
      cases pre with
      | nil => cases eq; exact Or.inl hs
      | cons b pre =>
        obtain ⟨rfl, ht⟩ := List.cons.inj eq
        exact Or.inr ⟨hp _ (.head _), ih.mpr ⟨_, _, _, ht, hs, fun _ h => hp _ (.tail _ h)⟩⟩

/-- Every occurrence of the target of a negative U has a strictly earlier
witness for the dual guard. This clause also applies at the root and leaf. -/
def BlocksUntil (bad target : L → Prop) (path : List L) :=
  ∀ pre s post, path = pre ++ s :: post → target s → ∃ z ∈ pre, bad z

theorem blocksUntil_iff (bad target : L → Prop) (path : List L) :
    BlocksUntil bad target path ↔ ¬ UntilOn (fun z => ¬ bad z) target path := by
  classical
  rw [untilOn_iff_prefix]
  unfold BlocksUntil
  grind

/-- Backward induction for an eventuality. Realization can stop at an
interior node as soon as the goal holds there. Otherwise its guard must
hold and one legal choice must win in every compatible child. -/
theorem forces_until_fork (C : Control J) (s : L) (b : J → LabelledTree J L)
    (guard goal : L → Prop) :
    Forces C (.fork s b) (UntilOn guard goal) ↔ goal s ∨
      (guard s ∧ ∃ c, ∀ j, C.allows c j → Forces C (b j) (UntilOn guard goal)) := by
  classical
  rw [forces_fork]
  by_cases now : goal s
  · constructor
    · exact fun _ => Or.inl now
    · exact fun _ => ⟨Classical.choice C.inhabited, fun j _ =>
        ⟨Classical.choice (plan_nonempty C (b j)), fun _ _ => Or.inl now⟩⟩
  · constructor
    · rintro ⟨c, wins⟩
      obtain ⟨j, hj⟩ := C.live c
      obtain ⟨plan, hp⟩ := wins j hj
      obtain ⟨path, ht⟩ := outcome_exists C (b j) plan
      refine Or.inr ⟨((hp path ht).resolve_left now).1, c, fun i hi => ?_⟩
      obtain ⟨pi, win⟩ := wins i hi
      exact ⟨pi, fun t h => ((win t h).resolve_left now).2⟩
    · rintro (h | ⟨guarded, c, wins⟩)
      · contradiction
      · refine ⟨c, fun j hj => ?_⟩
        obtain ⟨plan, hp⟩ := wins j hj
        exact ⟨plan, fun path ht => Or.inr ⟨guarded, hp path ht⟩⟩

variable {n k : Nat} {Atom : Type}

/-- Realization at the root of a subtree. The four temporal forms are
Definitions 21–22. For a negative G or U the witness is a co-strategy. -/
def Realizes (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (t : LabelledTree (Profile n k) L) : NormalForm (Fin n) Atom → Prop
  | .until false A φ ψ => Forces (coalition hk A) t (UntilOn (label · φ) (label · ψ))
  | .always true A φ => Forces (response hk A) t (UntilOn (fun _ => True) (label · φ.dual))
  | .always false A φ => Forces (coalition hk A) t (fun path => ∀ s ∈ path, label s φ)
  | .until true A φ ψ => Forces (response hk A) t (BlocksUntil (label · φ.dual) (label · ψ))
  | _ => False

theorem realizes_until_leaf (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (A φ ψ) : Realizes hk label (.leaf s) (.until false A φ ψ) ↔ label s ψ := by
  simp [Realizes, UntilOn]

theorem realizes_negAlways_leaf (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (A φ) : Realizes hk label (.leaf s) (.always true A φ) ↔ label s φ.dual := by
  simp [Realizes, UntilOn]

theorem realizes_always_leaf (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (A φ) : Realizes hk label (.leaf s) (.always false A φ) ↔ label s φ := by
  simp [Realizes]

theorem realizes_negUntil_leaf (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (A φ ψ) : Realizes hk label (.leaf s) (.until true A φ ψ) ↔ ¬ label s ψ := by
  simp [Realizes, blocksUntil_iff, UntilOn]

theorem realizes_until_fork (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (b : Profile n k → LabelledTree (Profile n k) L) (A φ ψ) :
    Realizes hk label (.fork s b) (.until false A φ ψ) ↔ label s ψ ∨ (label s φ ∧
      ∃ m : Move A k, ∀ j, (MoveTable.game n k hk).Compatible A none m j →
        Realizes hk label (b j) (.until false A φ ψ)) :=
  forces_until_fork ..

theorem realizes_negAlways_fork (hk : 0 < k) (label : L → NormalForm (Fin n) Atom → Prop)
    (s : L) (b : Profile n k → LabelledTree (Profile n k) L) (A φ) :
    Realizes hk label (.fork s b) (.always true A φ) ↔ label s φ.dual ∨
      ∀ m : Move A k, ∃ j, (MoveTable.game n k hk).Compatible A none m j ∧
        Realizes hk label (b j) (.always true A φ) := by
  simp only [Realizes, forces_until_fork, true_and, response_step]

end ATL.LabelledTree
