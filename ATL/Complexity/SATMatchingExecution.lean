import ATL.Complexity.SATMatching
import ATL.Satisfiability.Agreement

/-! SAT-029. A shared, instrumented elimination procedure returning both
its answer and the number of candidate/profile tests. The cost unit is
that of MatchingCost. Parsing, allocation, lookup, list operations and
the internal work of a single match are outside this count. -/
namespace ATL.Complexity.SATMatching
open Encoding TypeElimination TypeElimination.Voting
variable {k p : Nat}

private theorem claim_of_request {g : InputFormula k p} {e : Eventuality k p}
    (h : Eventuality.ofFormula g = some e) : e.claim = g := by
  unfold Eventuality.ofFormula at h
  split at h <;> simp at h <;> subst e <;> rfl

theorem requests_nodup (rows : Rows k p) : (requests rows).Nodup := by
  suffices ∀ xs : List (InputFormula k p), xs.Nodup →
      (xs.filterMap Eventuality.ofFormula).Nodup from this _ (eraseDups_spec _).1
  intro xs
  induction xs with
  | nil => exact fun _ => .nil
  | cons g xs ih =>
    intro nd
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rw [List.filterMap_cons]
    cases h : Eventuality.ofFormula g with
    | none => exact ih tail
    | some e =>
      refine List.nodup_cons.mpr ⟨?_, ih tail⟩
      intro dup
      obtain ⟨z, mem, hz⟩ := List.mem_filterMap.mp dup
      exact fresh (((claim_of_request hz).symm.trans (claim_of_request h)) ▸ mem)

theorem requested_iff (rows : Rows k p) (e : Eventuality k p) :
    e ∈ requests rows ↔ ∃ row ∈ rows, e.claim ∈ row := by
  constructor
  · intro h
    obtain ⟨g, mem, hg⟩ := List.mem_filterMap.mp h
    rw [claim_of_request hg]
    exact List.mem_flatten.mp (List.mem_eraseDups.mp mem)
  · intro h
    exact List.mem_filterMap.mpr ⟨e.claim, List.mem_eraseDups.mpr (List.mem_flatten.mpr h),
      by cases e <;> rfl⟩

variable (f : InputFormula k p) (rows : Rows k p)

abbrev Entry (k p n : Nat) := Eventuality k p × Vector Bool n × Nat

/-- Each execution of a table returns all row answers and one charge. -/
def cache : List (Entry k p rows.length) :=
  (requests rows).map fun e => (e, MatchingCost.table f e rows rows.length)

theorem cache_keys : (cache f rows).map Prod.fst = requests rows := by
  simp [cache, List.map_map, Function.comp_def]

def consult (i : Fin rows.length) (entry : Entry k p rows.length) : Bool :=
  !decide (entry.1.claim ∈ rows[i.val]) || entry.2.1[i.val]

theorem consult_spec (i : Fin rows.length) :
    (cache f rows).all (consult rows i) = true ↔
      ∀ e : Eventuality k p, e.claim ∈ rows[i.val] → Eventuality.hasWitness f e rows i = true := by
  rw [List.all_eq_true]
  have entry (e : Eventuality k p) :
      (MatchingCost.table f e rows rows.length).1[i.val] = Eventuality.hasWitness f e rows i :=
    ((MatchingCost.table_spec ..).1 i).trans (Eventuality.witnessTable_correct ..)
  constructor
  · intro h e he
    have mem := (requested_iff rows e).mpr ⟨_, List.getElem_mem .., he⟩
    have yes := h _ (List.mem_map.mpr ⟨e, mem, rfl⟩)
    simpa [consult, he, entry] using yes
  · intro h x mem
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp mem
    by_cases he : e.claim ∈ rows[i.val]
    · simp [consult, he, entry, h e he]
    · simp [consult, he]

/-- Materialize each list once. Selection and accounting read projections
of the very same entries. All decisions use the old rows. -/
def sweep : Rows k p × Nat :=
  let tables := cache f rows
  let scans := rows.map (MatchingCost.next f rows)
  let keep := fun i : Fin rows.length =>
    (scans[i.val]'(by simp [scans])).1 && tables.all (consult rows i)
  let kept := ((List.finRange rows.length).filter keep).map fun i => rows[i.val]
  (kept, (tables.map fun e => e.2.2).sum + (scans.map Prod.snd).sum)

theorem sweep_eq : sweep f rows = (prune f rows, roundCost f rows) := by
  refine Prod.ext ?_ ?_
  · rw [prune_eq_individual]
    apply congrArg (List.map (fun i : Fin rows.length => rows[i.val]))
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [List.getElem_map, Bool.and_eq_true, (MatchingCost.next_spec ..).1,
      consult_spec, passes_iff]
  · simp only [sweep, cache, roundCost, List.map_map, Function.comp_def]

/-- Charge the current round even if it is stationary. Exhausted fuel
returns the current rows without performing a further sweep. -/
def execute : Nat → Rows k p → Rows k p × Nat
  | 0, xs => (xs, 0)
  | fuel+1, xs =>
    let now := sweep f xs
    if now.1 = xs then now else
      let later := execute fuel now.1
      (later.1, now.2 + later.2)

/-- At the first equality the last sweep is paid exactly once. -/
theorem stationary (fuel : Nat) (fixed : prune f rows = rows) :
    execute f (fuel+1) rows = (rows, roundCost f rows) := by
  rw [execute, sweep_eq, fixed]
  simp

/-- After deletion continue from the reduced family, retaining the
charge for the old family. -/
theorem deletion (fuel : Nat) (changed : prune f rows ≠ rows) :
    execute f (fuel+1) rows =
      let later := execute f fuel (prune f rows)
      (later.1, roundCost f rows + later.2) := by
  rw [execute, sweep_eq]
  simp only [if_neg changed]

theorem execute_eq (fuel : Nat) :
    execute f fuel rows = (rounds f fuel rows, cost f fuel rows) := by
  induction fuel generalizing rows with
  | zero => rfl
  | succ fuel ih =>
    rw [execute, sweep_eq, rounds, cost]
    by_cases fixed : prune f rows = rows
    · have stable (n : Nat) : rounds f n rows = rows := by
        induction n <;> simp_all only [rounds]
      simp only [fixed, if_true, stable, Nat.add_zero]
    · simp only [if_neg fixed, ih]

theorem from_types : execute f (types f).length (types f) =
    (survivors f, cost f (types f).length (types f)) := by
  rw [execute_eq, rounds_survivors f _ (Nat.le_refl _)]

/-- Invalid words perform no matching tests. -/
def run (w : Word) : Bool × Nat :=
  match SATInput.parse w with
  | none => (false, 0)
  | some x =>
    let result := execute x.tree (types x.tree).length (types x.tree)
    (result.1.any (fun row => decide (x.tree ∈ row)), result.2)

/-- Exact payment on every successfully parsed word, including cases
where the next tests visit only a prefix of their candidate lists. -/
theorem run_cost {w : Word} {x : FormulaInput} (ok : SATInput.parse w = some x) :
    (run w).2 = cost x.tree (types x.tree).length (types x.tree) := by
  simp only [run, ok, from_types]

/-- The same execution answers the supplied-signature question and
charges at most 2^(7B) matching calls, including the final round. -/
theorem run_spec (w : Word) :
    ((run w).1 = true ↔ SATInput.language w) ∧ (run w).2 ≤ 2^(7 * w.length) := by
  rw [show SATInput.language w = (suppliedSAT w = true) from propext (suppliedSAT_iff w).symm]
  unfold run
  cases h : SATInput.parse w with
  | none => simp [SATInput.rejected h]
  | some x =>
    obtain ⟨eq, pos⟩ := (SATInput.parse_iff w x).mp h
    simp only [from_types]
    refine ⟨?_, encoded h⟩
    have read := (decodeFormula_iff w x).mpr eq
    rw [suppliedSAT, onFormula, read]
    change _ ↔ x.sat = true
    rw [FormulaInput.sat_iff, ← accepts_iff_finiteSatisfiable pos]
    simp [rejects]

end ATL.Complexity.SATMatching
