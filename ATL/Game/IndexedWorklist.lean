import ATL.Game.AttractorCounters

namespace ATL.Attractor.Indexed
variable {n : Nat}

/-- A successful expansion is recorded exactly where the incoming row is visited. -/
structure Result (n : Nat) where
  counters : Counters n
  expanded : List (Fin n)
  pops : Nat := 0

private def ready (degrees : Vector Nat n) (owner target : Fin n → Bool) (c : Counters n) (v : Fin n) :=
  target v || (if owner v then decide (c.left v < degrees[v.val]) else decide (c.left v = 0))

private def walk (g : Graph n) (degrees : Vector Nat n) (owner target : Fin n → Bool)
    (fuel : Nat) (c : Counters n) (queue : List (Fin n)) (prior : Nat) : Result n :=
  match queue with
  | [] => ⟨c, [], prior⟩
  | v :: tail =>
    if c.seen v || !(ready degrees owner target c v) then walk g degrees owner target fuel c tail (prior + 1)
    else match fuel with
      | 0 => ⟨c, [], prior + 1⟩
      | k+1 =>
        let (next, work) := propagate g c v tail
        let r := walk g degrees owner target k next work (prior + 1)
        ⟨r.counters, v :: r.expanded, r.pops⟩
termination_by (fuel, queue.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (Nat.lt_succ_self _) | exact Prod.Lex.right _ (Nat.lt_succ_self _)

private def degrees (g : Graph n) := Vector.ofFn fun v => (g.succ v).length

def solve (edges : List (Fin n × Fin n)) (owner target : Fin n → Bool) : Result n :=
  let g := build edges
  walk g (degrees g) owner target n (start g) (List.finRange n) 0

private theorem ready_eq (g : Graph n) (owner target : Fin n → Bool) (c : Counters n)
    (exactC : Exact g c) (todo : List (Fin n)) (agree : ∀ x, c.seen x = true ↔ x ∉ todo) (v : Fin n) :
    ready (degrees g) owner target c v = true ↔ Attractor.eligible g.succ owner target todo v = true := by
  cases h : owner v <;> simp [ready, degrees, Attractor.eligible, h, zero_iff g c exactC,
    some_iff g c exactC, agree, List.any_eq_true, List.all_eq_true]

private theorem simulate (edges : List (Fin n × Fin n)) (owner target : Fin n → Bool)
    (k : Nat) (c : Counters n) (todo queue : List (Fin n)) (prior : Nat)
    (budget : todo.length ≤ k) (hc : Exact (build edges) c)
    (agree : ∀ x, c.seen x = true ↔ x ∉ todo) :
    let g := build edges
    let r := walk g (degrees g) owner target k c queue prior
    let rest := Attractor.run g.succ g.pred owner target todo queue
    r.expanded.Nodup ∧ (∀ x ∈ r.expanded, x ∈ todo) ∧
      (∀ x, r.counters.seen x = true ↔ x ∉ rest) ∧
      r.pops = prior + queue.length + visits g r.expanded := by
  dsimp only
  let g := build edges
  rw [show build edges = g from rfl]
  cases queue with
  | nil => simpa [walk, Attractor.run, visits] using agree
  | cons v tail =>
    have law := ready_eq g owner target c hc todo agree v
    rw [walk.eq_def g (degrees g) owner target k c (v :: tail) prior, Attractor.run]
    by_cases mem : v ∈ todo
    · have fresh : c.seen v = false := by cases h : c.seen v <;> simp_all
      by_cases yes : Attractor.eligible g.succ owner target todo v = true
      · have ok := law.mpr yes
        cases k with
        | zero => have := Attractor.remove_lt v todo mem; omega
        | succ k =>
          have small := Attractor.remove_lt v todo mem
          have next (x : Fin n) : (mark g c v).seen x = true ↔ x ∉ Attractor.remove v todo := by
            rw [seen_mark, agree]
            by_cases h : x = v <;> simp [Attractor.remove, h]
          obtain ⟨nd, sub, correct, cost⟩ := simulate edges owner target k (mark g c v)
            (Attractor.remove v todo) (g.pred v ++ tail) (prior + 1) (by omega) (exact_mark edges c v hc) next
          simp only [mem, dif_pos, yes, if_true, fresh, ok, Bool.not_true, Bool.false_or,
            Bool.false_eq_true, if_false, propagate_eq g c v tail fresh]
          refine ⟨List.nodup_cons.mpr ⟨?_,nd⟩, ?_, correct, ?_⟩
          · intro h
            simpa [Attractor.remove] using sub v h
          · intro x hx
            rcases List.mem_cons.mp hx with eq | hm
            · exact eq ▸ mem
            · exact List.mem_filter.mp (sub x hm) |>.1
          · simp only [g, List.length_append] at cost
            simp only [g, List.length_cons, visits]
            omega
      · have no : ready (degrees g) owner target c v = false := by
          cases h : ready (degrees g) owner target c v <;> simp_all
        simpa [mem, fresh, no, yes, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using simulate edges owner target k c todo tail (prior + 1) budget hc agree
    · have old := (agree v).mpr mem
      simpa [mem, old, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using simulate edges owner target k c todo tail (prior + 1) budget hc agree
termination_by (k, queue.length)
decreasing_by all_goals subst_vars; first | exact Prod.Lex.left _ _ (Nat.lt_succ_self _) | exact Prod.Lex.right _ (Nat.lt_succ_self _)

/-- The counter worklist returns exactly the reference attractor and expands
each marked vertex at most once, even with repeated queue entries. -/
theorem solve_spec (edges : List (Fin n × Fin n)) (owner target : Fin n → Bool) :
    let g := build edges
    let r := solve edges owner target
    r.expanded.Nodup ∧ ∀ x, r.counters.seen x = true ↔
      x ∉ Attractor.remaining (List.finRange n) g.succ g.pred owner target := by
  let g := build edges
  have init (x : Fin n) : (start g).seen x = true ↔ x ∉ List.finRange n := by
    simp [Counters.seen, start, List.mem_finRange, read]
  have h := simulate edges owner target n (start g) (List.finRange n) (List.finRange n) 0
    (by simp) (exact_start g) init
  exact ⟨h.1, h.2.2.1⟩

/-- Exact queue balance and linear bounds for the propagation phase.
The initial queue has n entries. Each scanned incoming occurrence appends one. -/
theorem solve_work (edges : List (Fin n × Fin n)) (owner target : Fin n → Bool) :
    let r := solve edges owner target
    let scanned := visits (build edges) r.expanded
    r.pops = n + scanned ∧ scanned ≤ edges.length ∧ r.pops ≤ n + edges.length := by
  let g := build edges
  have init (x : Fin n) : (start g).seen x = true ↔ x ∉ List.finRange n := by
    simp [Counters.seen, start, List.mem_finRange, read]
  have h := simulate edges owner target n (start g) (List.finRange n) (List.finRange n) 0
    (by simp) (exact_start g) init
  have balance : (solve edges owner target).pops = n + visits g (solve edges owner target).expanded := by
    simpa only [solve, g, List.length_finRange, Nat.zero_add] using h.2.2.2
  have bound := visits_le_edges edges (solve edges owner target).expanded h.1
  exact ⟨balance, bound, by rw [balance]; exact Nat.add_le_add_left bound n⟩

/- A loop and two parallel edges. With every vertex a target, all three
incoming occurrences are visited; with no existential target, none are. -/
/-- info: [(5, 3), (2, 0)] -/
#guard_msgs in
#eval
  let edges : List (Fin 2 × Fin 2) := [(0,0), (0,1), (0,1)]
  [true, false].map fun isTarget =>
    let r := solve edges (fun _ => true) (fun _ => isTarget)
    (r.pops, visits (build edges) r.expanded)

end ATL.Attractor.Indexed
