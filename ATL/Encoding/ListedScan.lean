import ATL.Encoding.GameBounds
import ATL.Model.IndexedATS

/-! Local intersection engine for LMO08 Theorem 4.2(4). The counters
measure list inspections, including the final nil test on a full scan.
State identifiers have type Fin q. No resolver is supplied. -/
namespace ATL.Encoding.Listed
variable {q k : Nat}

/-- The proposal at a given position and the number of menu cells inspected. -/
def pick : List (List (Fin q)) → Nat → List (Fin q) × Nat
  | [], _ => ([], 1)
  | x :: _, 0 => (x, 1)
  | _ :: xs, i+1 =>
    let r := pick xs i
    (r.1, r.2+1)

theorem pick_spec (xs : List (List (Fin q))) (i : Fin xs.length) :
    pick xs i.val = (xs.get i, i.val+1) := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [pick, ih i]

/-- Count every listed occurrence even when the identifier is repeated. -/
def probe (t : Fin q) : List (Fin q) → Bool × Nat
  | [] => (false, 1)
  | u :: us =>
    let r := probe t us
    (r.1 || decide (u = t), r.2+1)

theorem probe_spec (t : Fin q) (xs : List (Fin q)) :
    (probe t xs).1 = true ↔ t ∈ xs := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih => simp only [probe, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]; grind

theorem probe_cost (t : Fin q) (xs : List (Fin q)) :
    (probe t xs).2 = xs.length + 1 := by
  induction xs <;> simp [probe, *]

/-- All proposals of the selected joint move must contain the candidate. -/
def test (t : Fin q) : List (List (Fin q)) → Bool × Nat
  | [] => (true, 1)
  | x :: xs =>
    let r := test t xs
    let a := probe t x
    (r.1 && a.1, r.2 + a.2 + 1)

def mass (xs : List (List (Fin q))) := (xs.map List.length).sum

theorem test_spec (t : Fin q) (xs : List (List (Fin q))) :
    (test t xs).1 = true ↔ ∀ x ∈ xs, t ∈ x := by
  induction xs <;> simp [test, *, probe_spec, and_comm]

theorem test_cost (t : Fin q) (xs : List (List (Fin q))) :
    (test t xs).2 = mass xs + 2 * xs.length + 1 := by
  unfold mass
  induction xs <;> simp [test, *, probe_cost] <;> omega

/-- Scan distinct state indices, rather than counting matches in a single
proposal. Repeated occurrences cannot manufacture a second successor. -/
def scan (xs : List (List (Fin q))) : List (Fin q) → List (Fin q) × Nat
  | [] => ([], 1)
  | t :: ts =>
    let a := test t xs
    let r := scan xs ts
    (if a.1 then t :: r.1 else r.1, r.2 + a.2 + 1)

theorem scan_filter (xs : List (List (Fin q))) (ts : List (Fin q)) :
    (scan xs ts).1 = ts.filter (fun t => (test t xs).1) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [scan, List.filter, ih]; cases (test t xs).1 <;> rfl

theorem scan_cost (xs : List (List (Fin q))) (ts : List (Fin q)) :
    (scan xs ts).2 = ts.length * (mass xs + 2 * xs.length + 2) + 1 := by
  induction ts with
  | nil => simp [scan]
  | cons t ts ih =>
    simp only [scan, ih, test_cost, List.length_cons, Nat.succ_mul]
    omega

def unique : List (Fin q) → Option (Fin q)
  | [t] => some t
  | _ => none

theorem unique_iff (xs : List (Fin q)) (nd : xs.Nodup) (t : Fin q) :
    unique xs = some t ↔ ∀ u, u ∈ xs ↔ u = t := by
  cases xs with
  | nil => exact ⟨by simp [unique], fun h => False.elim (by simpa using (h t).mpr rfl)⟩
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [unique, Option.some.injEq, List.mem_singleton]
      exact ⟨fun e u => by rw [e], fun h => (h x).mp rfl⟩
    | cons y ys =>
      refine ⟨by simp [unique], fun h => ?_⟩
      have ex := (h x).mp (by simp)
      have ey := (h y).mp (by simp)
      exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl (ex.trans ey.symm)))).elim

def resolve (xs : List (List (Fin q))) : Option (Fin q) × Nat :=
  let r := scan xs (List.finRange q)
  (unique r.1, r.2)

theorem resolve_iff (xs : List (List (Fin q))) (t : Fin q) :
    (resolve xs).1 = some t ↔ ∀ u, (∀ x ∈ xs, u ∈ x) ↔ u = t := by
  simp only [resolve, scan_filter]
  rw [unique_iff _ (List.Nodup.sublist List.filter_sublist (List.nodup_finRange _))]
  simp only [List.mem_filter, List.mem_finRange, true_and, test_spec]

theorem resolve_cost (xs : List (List (Fin q))) :
    (resolve xs).2 = q * (mass xs + 2 * xs.length + 2) + 1 := by
  simp [resolve, scan_cost]

end ATL.Encoding.Listed
