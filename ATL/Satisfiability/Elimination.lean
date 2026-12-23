import ATL.Satisfiability.SemanticWitness

/-! Simultaneous elimination of types failing a next or eventuality obligation.
All tests in a round use the same candidate family. -/
namespace ATL.TypeElimination

open Voting
variable {n p : Nat}

private def requestsWitness (root : InputFormula n p) (rows : List (List (InputFormula n p)))
    (i : Fin rows.length) : InputFormula n p → Bool
  | .until c a b => Eventuality.hasWitness root (.reach c a b) rows i
  | .neg (.always c a) => Eventuality.hasWitness root (.escape c a) rows i
  | _ => true

def passes (root : InputFormula n p) (rows : List (List (InputFormula n p))) (i : Fin rows.length) :=
  survivesNext root rows[i.val] rows && rows[i.val].all (requestsWitness root rows i)

theorem passes_iff (root : InputFormula n p) (rows : List (List (InputFormula n p))) (i : Fin rows.length) :
    passes root rows i = true ↔ survivesNext root rows[i.val] rows = true ∧
      ∀ e : Eventuality n p, e.claim ∈ rows[i.val] → Eventuality.hasWitness root e rows i = true := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h e he
    cases e with
    | reach c a b => exact h (.until c a b) he
    | escape c a => exact h (.neg (.always c a)) he
  · intro h x hx
    cases x with
    | «until» c a b => exact h (.reach c a b) hx
    | neg x =>
      cases x with
      | always c a => exact h (.escape c a) hx
      | _ => rfl
    | _ => rfl

/-- Each distinct requested formula contributes one table, even when it
occurs in multiple rows. This works for arbitrary lists of candidate rows. -/
private def requests (rows : List (List (InputFormula n p))) :=
  rows.flatten.eraseDups.filterMap Eventuality.ofFormula

private theorem requested (rows : List (List (InputFormula n p))) (i : Fin rows.length)
    (e : Eventuality n p) (inside : e.claim ∈ rows[i.val]) : e ∈ requests rows := by
  exact List.mem_filterMap.mpr ⟨e.claim, List.mem_eraseDups.mpr
    (List.mem_flatten.mpr ⟨_, List.getElem_mem .., inside⟩), by cases e <;> rfl⟩

private def tables (root : InputFormula n p) (rows : List (List (InputFormula n p))) :=
  (requests rows).map fun e => (e, Eventuality.witnessTable root e rows rows.length)

private def consult (row : List (InputFormula n p)) (i : Fin k)
    (entry : Eventuality n p × Vector Bool k) :=
  !decide (entry.1.claim ∈ row) || entry.2[i.val]

private theorem consult_correct (root : InputFormula n p) (rows : List (List (InputFormula n p)))
    (i : Fin rows.length) :
    (tables root rows).all (consult rows[i.val] i) = true ↔
      ∀ e : Eventuality n p, e.claim ∈ rows[i.val] → Eventuality.hasWitness root e rows i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h e he
    have ok := h _ (List.mem_map.mpr ⟨e, requested rows i e he, rfl⟩)
    simpa [consult, he, Eventuality.witnessTable_correct, Eventuality.hasWitness] using ok
  · intro h entry mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    by_cases he : e.claim ∈ rows[i.val]
    · simpa [consult, he, Eventuality.witnessTable_correct, Eventuality.hasWitness] using h e he
    · simp [consult, he]

private def kept (root : InputFormula n p) (rows : List (List (InputFormula n p))) :=
  let cache := tables root rows
  (List.finRange rows.length).filter fun i =>
    survivesNext root rows[i.val] rows && cache.all (consult rows[i.val] i)

private theorem kept_spec (root : InputFormula n p) (rows) :
    kept root rows = (List.finRange rows.length).filter (passes root rows) := by
  apply List.filter_congr
  intro i _
  have eq : ((survivesNext root rows[i.val] rows && (tables root rows).all (consult rows[i.val] i)) = true) ↔
      passes root rows i = true := by
    rw [Bool.and_eq_true, consult_correct, passes_iff]
  cases hx : (survivesNext root rows[i.val] rows && (tables root rows).all (consult rows[i.val] i)) <;>
    cases hy : passes root rows i <;> simp_all

/-- Keep passing indices in their original order, including repeated labels. -/
def prune (root : InputFormula n p) (rows : List (List (InputFormula n p))) :=
  (kept root rows).map fun i => rows[i.val]

/-- The shared tables keep exactly the indices selected by checking each
candidate separately, with equality of the resulting ordered lists. -/
theorem prune_eq_individual (root : InputFormula n p) (rows) :
    prune root rows = ((List.finRange rows.length).filter (passes root rows)).map
      (fun i => rows[i.val]) := by
  simp only [prune, kept_spec]

private theorem restore (rows : List α) :
    (List.finRange rows.length).map (fun i => rows[i.val]) = rows := by
  apply List.ext_getElem <;> simp

theorem prune_sublist (root : InputFormula n p) (rows) : (prune root rows).Sublist rows := by
  conv => rhs; rw [← restore rows]
  unfold prune
  rw [kept_spec]
  exact List.filter_sublist.map _

theorem prune_fixed_iff (root : InputFormula n p) (rows) :
    prune root rows = rows ↔ ∀ i, passes root rows i = true := by
  have sub : (kept root rows).Sublist (List.finRange rows.length) := List.filter_sublist
  constructor
  · intro fixed i
    have len : (kept root rows).length = (List.finRange rows.length).length := by
      simpa only [prune, List.length_map, List.length_finRange] using congrArg List.length fixed
    have hi : i ∈ kept root rows := (sub.length_eq.mp len).symm ▸ List.mem_finRange i
    rw [kept_spec] at hi
    exact (List.mem_filter.mp hi).2
  · intro all
    have eq : kept root rows = List.finRange rows.length := by
      simp [kept_spec, List.filter_eq_self, all]
    simpa only [prune, eq] using restore rows

/-- Iterate until the first fixed point, with one unit of fuel per possible deletion. -/
private def iterate (root : InputFormula n p) : Nat → List (List (InputFormula n p)) →
    List (List (InputFormula n p))
  | 0, rows => rows
  | k+1, rows =>
    let next := prune root rows
    if next = rows then rows else iterate root k next

def survivors (root : InputFormula n p) := iterate root (types root).length (types root)

private theorem iterate_spec (root : InputFormula n p) (fuel : Nat) (rows)
    (room : rows.length ≤ fuel) :
    (iterate root fuel rows).Sublist rows ∧ prune root (iterate root fuel rows) = iterate root fuel rows := by
  induction fuel generalizing rows with
  | zero =>
    have eq : rows = [] := List.length_eq_zero_iff.mp (by omega)
    subst rows
    exact ⟨List.Sublist.refl _, rfl⟩
  | succ k ih =>
    have sub := prune_sublist root rows
    by_cases fixed : prune root rows = rows
    · simp [iterate, fixed]
    · have lt : (prune root rows).length < rows.length :=
        Nat.lt_of_le_of_ne sub.length_le (fun eq => fixed (sub.length_eq.mp eq))
      obtain ⟨small, stable⟩ := ih (prune root rows) (by omega)
      simpa only [iterate, if_neg fixed] using And.intro (small.trans sub) stable

/-- Elimination only removes candidate rows. This public length consequence is
used when transporting syntactic bounds to the scheduled finite model. -/
theorem survivors_length_le_types (root : InputFormula n p) :
    (survivors root).length ≤ (types root).length :=
  (iterate_spec root _ _ (Nat.le_refl _)).1.length_le

theorem survivors_fixed (root : InputFormula n p) : prune root (survivors root) = survivors root :=
  (iterate_spec root _ _ (Nat.le_refl _)).2

theorem survivor_obligations (root : InputFormula n p) (i : Fin (survivors root).length) :
    survivesNext root (survivors root)[i.val] (survivors root) = true ∧
    ∀ e : Eventuality n p, e.claim ∈ (survivors root)[i.val] →
      Eventuality.hasWitness root e (survivors root) i = true :=
  (passes_iff ..).mp ((prune_fixed_iff ..).mp (survivors_fixed root) i)

theorem survivor_isType (root : InputFormula n p) {row} (h : row ∈ survivors root) :
    IsType root (· ∈ row) :=
  isType_of_mem ((iterate_spec root _ _ (Nat.le_refl _)).1.subset h)

variable {State : Type}

private def Covers (M : Model (Fin n) State (Fin p)) (root : InputFormula n p)
    (rows : List (List (InputFormula n p))) :=
  ∀ s, ∃ row ∈ rows, Represents M s root row

private theorem covers_prune (M : Model (Fin n) State (Fin p)) (root : InputFormula n p)
    (rows) (cover : Covers M root rows) : Covers M root (prune root rows) := by
  have indexed (s) : ∃ i : Fin rows.length, Represents M s root rows[i.val] := by
    obtain ⟨row, mem, rep⟩ := cover s
    obtain ⟨j, hj, eq⟩ := List.getElem_of_mem mem
    exact ⟨⟨j,hj⟩, eq.symm ▸ rep⟩
  intro s
  obtain ⟨i, rep⟩ := indexed s
  have pass : passes root rows i = true := by
    apply (passes_iff ..).mpr
    refine ⟨stateType_survivesNext M s root _ rows rep (fun j => cover (M.next s j)), ?_⟩
    intro e mem
    cases e with
    | reach c a b => exact Eventuality.reach_hasWitness M root c a b rows indexed s i rep mem
    | escape c a => exact Eventuality.escape_hasWitness M root c a rows indexed s i rep mem
  have keep : i ∈ kept root rows := by
    rw [kept_spec]
    exact List.mem_filter.mpr ⟨List.mem_finRange _, pass⟩
  exact ⟨_, List.mem_map.mpr ⟨i, keep, rfl⟩, rep⟩

private theorem covers_iterate (M : Model (Fin n) State (Fin p)) (root : InputFormula n p)
    (fuel : Nat) (rows) (cover : Covers M root rows) : Covers M root (iterate root fuel rows) := by
  induction fuel generalizing rows with
  | zero => exact cover
  | succ k ih =>
    by_cases fixed : prune root rows = rows
    · simpa only [iterate, if_pos fixed] using cover
    · simpa only [iterate, if_neg fixed] using ih _ (covers_prune M root rows cover)

theorem represented_in_survivors (M : Model (Fin n) State (Fin p)) (root : InputFormula n p) (s : State) :
    ∃ row ∈ survivors root, Represents M s root row :=
  covers_iterate M root _ _ (fun t => (isType_iff_enumerated root _).mp (stateType_isType M t root)) s

/-- Failure to retain any occurrence of the root rules out every satisfying model. -/
theorem satisfied_has_survivor (M : Model (Fin n) State (Fin p)) (s : State) (root : InputFormula n p)
    (truth : M.Satisfies root.decode s) : ∃ row ∈ survivors root, root ∈ row := by
  obtain ⟨row, mem, rep⟩ := represented_in_survivors M root s
  exact ⟨row, mem, (rep root).mpr ⟨root_mem_closure root, truth⟩⟩

/-- An executable rejection test for the input formula. -/
def rejects (root : InputFormula n p) : Bool :=
  !(survivors root).any fun row => decide (root ∈ row)

theorem rejects_sound (root : InputFormula n p) (rejected : rejects root = true)
    (M : Model (Fin n) State (Fin p)) (s : State) : ¬ M.Satisfies root.decode s := by
  intro truth
  obtain ⟨row, mem, hit⟩ := satisfied_has_survivor M s root truth
  have yes : (survivors root).any (fun row => decide (root ∈ row)) = true :=
    List.any_eq_true.mpr ⟨row, mem, decide_eq_true hit⟩
  simp [rejects, yes] at rejected

/-- The combined round removes a locally consistent until loop whose only
successor keeps deferring the goal. -/
example :
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    let u := InputFormula.until #v[true] a b
    let row := (closure u).filter fun x => decide (x ∈ [a, .neg b, u, .next #v[true] u])
    survivesNext u row [row] = true ∧ prune u [row] = [] := by decide

/-- A fixed number of rounds is enough when an implementation does
not detect early stabilization. Extra rounds leave a fixed list intact. -/
def rounds (root : InputFormula n p) : Nat → List (List (InputFormula n p)) →
    List (List (InputFormula n p))
  | 0, rows => rows
  | k+1, rows => rounds root k (prune root rows)

theorem rounds_survivors (root : InputFormula n p) (fuel : Nat)
    (room : (types root).length ≤ fuel) :
    rounds root fuel (types root) = survivors root := by
  have stable (rows) (fixed : prune root rows = rows) (k : Nat) :
      rounds root k rows = rows := by
    induction k <;> simp_all only [rounds]
  have eq (k : Nat) (rows) : rounds root k rows = iterate root k rows := by
    induction k generalizing rows with
    | zero => rfl
    | succ k ih =>
      rw [rounds,iterate]
      by_cases h : prune root rows = rows
      · rw [if_pos h,h,stable rows h]
      · rw [if_neg h,ih]
  have add (i j : Nat) (rows) :
      rounds root (i+j) rows = rounds root j (rounds root i rows) := by
    induction i generalizing rows with
    | zero => simp [rounds]
    | succ i ih => rw [Nat.succ_add,rounds,rounds,ih]
  rw [← Nat.add_sub_of_le room,add,eq (types root).length]
  exact stable _ (survivors_fixed root) _

end ATL.TypeElimination
