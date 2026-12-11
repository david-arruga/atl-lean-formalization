import ATL.Satisfiability.OneStepGame

/-! Preservation of genuine state types by the executable next-step filter. -/
namespace ATL.TypeElimination.Voting

variable {n m p : Nat} {State : Type}
open InputFormula

/-- At every signed profile, all triggered requests can be met at a single
actual successor. The model may have infinitely many states or legal moves. -/
theorem matching_successor (M : Model (Fin n) State (Fin p)) (s : State)
    (root : InputFormula n p) (owner : Fin m → Vector Bool n) (body : Fin m → InputFormula n p)
    (inside : ∀ i, body i ∈ closure root) (v : Profile n m) :
    ∃ j : (a : Fin n) → M.Action s a, Matching owner body (stateType M s root)
      (stateType M (M.next s j) root) v := by
  classical
  let P := stateType M s root
  let C := fun i => members (owner i)
  have hc := stateType_nextCompatible M s root
  let defaultMove (a : Fin n) := Classical.choice (M.actionNonempty s a)
  let win (i : Fin m) (h : P (.next (owner i) (body i))) := (hc.positive _ _ h).choose
  let act (a : Fin n) (i : Fin m) :=
    if h : P (.next (owner i) (body i)) ∧ C i a then win i h.1 a h.2 else defaultMove a
  let base (a : Fin n) := (v a).elim (act a) (fun _ => defaultMove a)
  let hit (i : Fin m) := P (.neg (.next (owner i) (body i))) ∧
    refutation owner v (owner i) = some i
  have pick : ∃ j : (a : Fin n) → M.Action s a,
      (∀ a, (lowMask v)[a.val] = true → j a = base a) ∧
      ∀ i, hit i → ¬ stateType M (M.next s j) root (body i) := by
    by_cases active : ∃ i, hit i
    · obtain ⟨i, neg, ref⟩ := active
      obtain ⟨j, compat, fails⟩ := hc.negative _ _ neg (fun a _ => base a)
      refine ⟨j, fun a ha => compat a (by simpa [C, members, ← mask_of_refutation ref] using ha), ?_⟩
      intro k hk
      have same := unique_coalition ref hk.2
      have eq : i = k := Option.some.inj (ref.symm.trans (same.symm ▸ hk.2))
      exact eq ▸ fails
    · exact ⟨base, fun _ _ => rfl, fun i h => (active ⟨i, h⟩).elim⟩
  obtain ⟨j, agrees, blocks⟩ := pick
  refine ⟨j, ?_, ?_⟩
  · intro i pos voted
    apply (hc.positive _ _ pos).choose_spec j
    intro a ha
    have vote := voted a ha
    rw [agrees a (by simp [lowMask, vote])]
    change (v a).elim (act a) (fun _ => defaultMove a) = win i pos a ha
    rw [vote]
    change act a i = win i pos a ha
    unfold act
    rw [dif_pos (And.intro pos ha : P (.next (owner i) (body i)) ∧ C i a)]
  · intro i neg matched
    apply (opposite_label (stateType_isType M _ root) (inside i)).mpr
    rcases matched with grand | ref
    · obtain ⟨k, compat, fails⟩ := hc.negative _ _ neg (fun a _ => j a)
      have eq : k = j := funext fun a => compat a (grand a)
      exact eq ▸ fails
    · exact blocks i ⟨neg, ref⟩

abbrev Represents (M : Model (Fin n) State (Fin p)) (s : State)
    (root : InputFormula n p) (row : List (InputFormula n p)) :=
  ∀ x, x ∈ row ↔ stateType M s root x

theorem stateType_survivesNext (M : Model (Fin n) State (Fin p)) (s : State)
    (root : InputFormula n p) (parent : List (InputFormula n p)) (rows)
    (rep : Represents M s root parent)
    (cover : ∀ j, ∃ row ∈ rows, Represents M (M.next s j) root row) :
    survivesNext root parent rows = true := by
  classical
  let owner := fun i : Fin (slots root).length => ((slots root)[i.val]).1
  let body := fun i : Fin (slots root).length => ((slots root)[i.val]).2
  have inside (i) : body i ∈ closure root := by
    have pair : (owner i, body i) ∈ slots root := List.getElem_mem ..
    exact closure_closed root _ ((mem_slots ..).mp pair) _ (by simp [obligations])
  have success (v : RootProfile root) : (chooseSuccessor root parent v rows).isSome = true := by
    obtain ⟨j, matched⟩ := matching_successor M s root owner body inside v
    obtain ⟨row, mem, truth⟩ := cover j
    have hm : Matches root parent row v :=
      ⟨fun i h vote => (truth _).mpr (matched.positive i ((rep _).mp h) vote),
       fun i h vote => (truth _).mpr (matched.negative i ((rep _).mp h) vote)⟩
    cases e : chooseSuccessor root parent v rows with
    | some => rfl
    | none => exact ((chooseSuccessor_none ..).mp e row mem hm).elim
  apply (survivesNext_iff ..).mpr
  intro j
  unfold selectChild
  split
  · exact success _
  · obtain ⟨row, mem, _⟩ := cover (fun a => Classical.choice (M.actionNonempty s a))
    cases rows <;> simp_all

/-- Apply only the one-step elimination rule for the specified number of rounds. -/
def nextRounds (root : InputFormula n p) : Nat → List (List (InputFormula n p))
  | 0 => types root
  | k + 1 =>
    let rows := nextRounds root k
    rows.filter fun row => survivesNext root row rows

theorem represented_after_nextRounds (M : Model (Fin n) State (Fin p))
    (root : InputFormula n p) (k : Nat) (s : State) :
    ∃ row ∈ nextRounds root k, Represents M s root row := by
  induction k generalizing s with
  | zero => exact (isType_iff_enumerated root _).mp (stateType_isType M s root)
  | succ k ih =>
    obtain ⟨row, mem, rep⟩ := ih s
    exact ⟨row, List.mem_filter.mpr ⟨mem, stateType_survivesNext M s root row _
      rep (fun j => ih (M.next s j))⟩, rep⟩

/-- A pending until can support itself through the next test. In the
singleton family the goal never appears. Eventuality fulfillment must
therefore impose a further condition on the surviving labels. -/
example :
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    let u := InputFormula.until #v[true] a b
    let row := (closure u).filter fun x => decide (x ∈ [a, .neg b, u, .next #v[true] u])
    IsType u (· ∈ row) ∧ u ∈ row ∧ survivesNext u row [row] = true ∧ b ∉ row := by
  dsimp only
  exact ⟨isType_of_mem (by decide), by decide⟩

end ATL.TypeElimination.Voting
