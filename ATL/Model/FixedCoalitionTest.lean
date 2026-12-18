import ATL.Model.CoalitionFamily
import ATL.Model.IndexedATS

/-! AHKV98, p. 16. Test the two fixed-A response clauses on a pair of
five-state systems. False chooses a row, true a column. The systems differ
only in their valuation of the unique atom. -/
namespace ATL.FixedCoalitionTest

abbrev State := Option (Bool × Bool)

def step : State → Bool → Bool → State
  | none, i, j => some (i, j)
  | some x, _, _ => some x

/-- At a leaf both indices denote the same singleton proposal. -/
def row (s : State) (i : Bool) (u : State) := ∃ j, step s i j = u
def column (s : State) (j : Bool) (u : State) := ∃ i, step s i j = u

theorem intersection (s : State) (i j : Bool) (u : State) :
    row s i u ∧ column s j u ↔ u = step s i j := by
  constructor
  · rintro ⟨⟨k, rfl⟩, ⟨l, h⟩⟩
    cases s with
    | none =>
      change some (l, j) = some (i, k) at h
      cases h
      rfl
    | some => rfl
  · rintro rfl
    exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩

theorem absorbing (x : Bool × Bool) (i : Bool) (u : State) :
    (row (some x) i u ↔ u = some x) ∧ (column (some x) i u ↔ u = some x) := by
  simp [row, column, step, eq_comm]

def value (diagonal : Bool) : State → Bool
  | none => false
  | some (i, j) => if diagonal then i == j else !j

def system (d : Bool) : IndexedATS Bool State Unit where
  Choice _ _ := Bool
  available _ _ := inferInstance
  allows s a := if a then column s else row s
  resolve s m := step s (m false) (m true)
  singleton s m t := by
    rw [← intersection]
    exact ⟨fun h => ⟨h false, h true⟩, fun h a => by cases a; exact h.1; exact h.2⟩
  label s _ := value d s = true

abbrev model (d : Bool) := (system d).toModel

def rel (s t : State) : Prop :=
  s.isSome = t.isSome ∧ value false s = value true t

theorem labels {s t : State} (h : rel s t) (p : Unit) :
    (model false).label s p ↔ (model true).label t p := by
  change value false s = true ↔ value true t = true
  rw [h.2]

/-- The responding row is fixed before the target column is revealed.
The order of arguments of R stays left-to-right in the reverse clause. -/
def Rows (R : State → State → Prop) (s t : State) : Prop :=
  ∀ i, ∃ k, ∀ l, ∃ j, R (step s i j) (step t k l)

theorem both_rows {s t : State} (h : rel s t) :
    Rows rel s t ∧ Rows (fun y x => rel x y) t s := by
  cases s <;> cases t
  · unfold Rows rel
    decide
  · cases h.1
  · cases h.1
  · exact ⟨fun _ => ⟨false, fun _ => ⟨false, h⟩⟩,
           fun _ => ⟨false, fun _ => ⟨false, h⟩⟩⟩

def A (a : Bool) := a = false
def complement (a : Bool) := ¬ A a
theorem rows_match {d e : Bool} {R : State → State → Prop}
    (rows : ∀ ⦃s t⦄, R s t → Rows R s t) :
    (model d).MatchesFor (model e).toGame R A := by
  intro s t h m
  let i : Bool := m false rfl
  obtain ⟨k, replies⟩ := rows h i
  refine ⟨fun _ _ => k, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨j, related⟩ := replies (v true)
  refine ⟨step s i j, ⟨fun a => if a then j else i, ?_, rfl⟩, ?_⟩
  · intro a ha
    cases ha
    rfl
  · change R _ (step t (v false) (v true))
    rw [hv false rfl]
    exact related

def query : Formula Bool Unit := .next complement (.atom ())

theorem left : (model false).Satisfies query none := by
  unfold query
  rw [Model.satisfies_next_iff_cpre]
  refine ⟨fun _ _ => false, fun j hj => ?_⟩
  change (! (j true)) = true
  rw [hj true (by unfold complement A; decide)]
  rfl

theorem right : ¬ (model true).Satisfies query none := by
  unfold query
  rw [Model.satisfies_next_iff_cpre]
  rintro ⟨m, force⟩
  let b : Bool := m true (by unfold complement A; decide)
  let joint : Bool → Bool := fun a => if a then b else !b
  have h := force joint (by
    intro a ha
    cases a
    · exact False.elim (ha rfl)
    · rfl)
  change ((!b) == b) = true at h
  revert h
  cases b <;> decide

theorem counterexample :
    rel none none ∧
    (∀ s t, rel s t → (∀ p, (model false).label s p ↔ (model true).label t p) ∧
      Rows rel s t ∧ Rows (fun y x => rel x y) t s) ∧
    (model false).Satisfies query none ∧ ¬ (model true).Satisfies query none :=
  ⟨⟨rfl, rfl⟩, fun _ _ h => ⟨labels h, both_rows h⟩, left, right⟩

theorem fixed : (model false).BisimulationFor (model true) (· = A) rel where
  atoms {_ _} h := labels h
  forth := by
    rintro _ rfl
    exact rows_match (fun {_ _} hr => (both_rows hr).1)
  back := by
    rintro _ rfl
    exact rows_match (fun {_ _} hr => (both_rows hr).2)

theorem ats_both :
    (system false).Matches (system true) rel A ∧
    (system true).Matches (system false) (fun y x => rel x y) A :=
  ⟨((system false).matches_iff _ _ _).mpr (fixed.forth A rfl),
   ((system true).matches_iff _ _ _).mpr (fixed.back A rfl)⟩

theorem fixed_iff {f : Formula Bool Unit}
    (ok : f.SupportedBy (· = A) (· = A)) {s t : State} (h : rel s t) :
    (model false).Satisfies f s ↔ (model true).Satisfies f t :=
  fixed.agree _ _ _ h f ok

/-- Even one-way matching fails for the complement on any label-respecting
relation containing the two roots. -/
theorem no_complement {R : State → State → Prop} (root : R none none)
    (atoms : ∀ ⦃s t⦄, R s t → ∀ p, (model false).label s p ↔ (model true).label t p)
    (stepB : (model false).MatchesFor (model true).toGame R complement) : False := by
  have ok : query.SupportedBy (· = complement) (fun _ => False) := ⟨rfl, trivial⟩
  exact right (ok.transfer atoms (by rintro _ rfl; exact stepB) (fun _ h => h.elim) root left)

theorem no_bisimulation {R : State → State → Prop} (root : R none none)
    (b : Model.AlternatingBisimulation (model false) (model true) R) : False :=
  right ((b.satisfies_iff query root).mp left)

end ATL.FixedCoalitionTest
