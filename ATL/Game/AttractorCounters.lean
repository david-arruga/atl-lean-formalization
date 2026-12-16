import ATL.Game.Attractor

/-! Indexed forward and reverse adjacency on Fin n. Counts include parallel
edge occurrences. A mark is applied at most once to its incoming adjacency. -/
namespace ATL.Attractor
namespace Indexed
variable {n : Nat}

def read (a : Vector α n) (i : Fin n) := a[i.val]
private def write (a : Vector α n) (i : Fin n) (v : α) := a.set i.val v

private theorem read_write (a : Vector α n) (i j : Fin n) (v : α) :
    read (write a i v) j = if j = i then v else read a j := by
  by_cases h : j = i
  · subst j
    simp [read, write]
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [read, write, h, ne]

structure Graph (n : Nat) where
  outgoing : Vector (List (Fin n)) n
  incoming : Vector (List (Fin n)) n

def Graph.succ (g : Graph n) (u : Fin n) := read g.outgoing u
def Graph.pred (g : Graph n) (v : Fin n) := read g.incoming v

private def insert (g : Graph n) (u v : Fin n) : Graph n :=
  ⟨write g.outgoing u (v :: g.succ u), write g.incoming v (u :: g.pred v)⟩

/-- Each input occurrence enters both adjacency lists, including loops. -/
def build : List (Fin n × Fin n) → Graph n
  | [] => ⟨Vector.replicate n [], Vector.replicate n []⟩
  | (u,v) :: edges => insert (build edges) u v

private theorem succ_insert (g : Graph n) (u v x : Fin n) :
    (insert g u v).succ x = if x = u then v :: g.succ u else g.succ x := read_write ..
private theorem pred_insert (g : Graph n) (u v y : Fin n) :
    (insert g u v).pred y = if y = v then u :: g.pred v else g.pred y := read_write ..

/-- Both indices have precisely the multiplicity in the input edge list. -/
theorem build_counts (edges : List (Fin n × Fin n)) (x y : Fin n) :
    ((build edges).succ x).count y = edges.count (x,y) ∧
    ((build edges).pred y).count x = edges.count (x,y) := by
  induction edges with
  | nil => simp [build, Graph.succ, Graph.pred, read]
  | cons e edges ih =>
    obtain ⟨u,v⟩ := e
    by_cases hx : x = u <;> by_cases hy : y = v <;> subst_vars <;>
      simp_all [build, succ_insert, pred_insert, Prod.ext_iff, eq_comm] <;>
      exact ih.2.symm.trans ih.1

/-- Each expansion scans the incoming edge list of its vertex once. -/
def visits (g : Graph n) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => (g.pred v).length + visits g vs

private theorem visits_insert (g : Graph n) (u v : Fin n) (xs : List (Fin n)) :
    visits (insert g u v) xs = visits g xs + xs.count v := by
  induction xs with
  | nil => simp [visits]
  | cons x xs ih =>
    by_cases h : x = v
    · subst x
      simp [visits, pred_insert, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp [visits, pred_insert, h, ih, List.count_cons_of_ne h, Nat.add_assoc]

/-- Every input edge occurrence can be charged only to an expansion of
its target. The input may contain loops and repeated pairs. -/
theorem visits_le_edges (edges : List (Fin n × Fin n)) (xs : List (Fin n)) (distinct : xs.Nodup) :
    visits (build edges) xs ≤ edges.length := by
  have once (v : Fin n) : xs.count v ≤ 1 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have nd := List.nodup_cons.mp distinct
      by_cases h : x = v
      · subst x
        simp [List.count_eq_zero_of_not_mem nd.1]
      · simpa [List.count_cons_of_ne h] using ih nd.2
  induction edges with
  | nil =>
    have zero (ys : List (Fin n)) : visits (build []) ys = 0 := by
      induction ys with
      | nil => rfl
      | cons y ys ih => simpa [visits, build, Graph.pred, read] using ih
    simp [zero]
  | cons e edges ih =>
    obtain ⟨u,v⟩ := e
    rw [build, visits_insert]
    exact Nat.add_le_add ih (once v)

structure Counters (n : Nat) where
  marked : Vector Bool n
  pending : Vector Nat n

def Counters.seen (c : Counters n) (x : Fin n) := read c.marked x
def Counters.left (c : Counters n) (x : Fin n) := read c.pending x

private def missing (seen : Fin n → Bool) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => (if seen v then 0 else 1) + missing seen vs

/-- Number of outgoing edge occurrences whose target is still unmarked. -/
def Exact (g : Graph n) (c : Counters n) :=
  ∀ x, c.left x = missing c.seen (g.succ x)

def start (g : Graph n) : Counters n :=
  ⟨Vector.replicate n false, Vector.ofFn fun x => (g.succ x).length⟩

theorem exact_start (g : Graph n) : Exact g (start g) := by
  intro x
  have count (vs : List (Fin n)) : missing (start g).seen vs = vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [missing, Counters.seen, start, read, ih, Nat.add_comm] at *
  simpa [Counters.left, start, read] using (count (g.succ x)).symm

private def notify : List (Fin n) → Vector Nat n → Vector Nat n
  | [], a => a
  | x :: xs, a => notify xs (write a x (read a x - 1))

private theorem notify_count (xs : List (Fin n)) (a : Vector Nat n) (u : Fin n) :
    read (notify xs a) u = read a u - xs.count u := by
  induction xs generalizing a with
  | nil => simp [notify]
  | cons x xs ih =>
    rw [notify, ih, read_write]
    by_cases eq : u = x
    · subst x
      simp [Nat.sub_sub, Nat.add_comm]
    · simp [eq, List.count_cons_of_ne (Ne.symm eq)]

/-- A repeated notification for the same winning vertex leaves every counter intact. -/
def mark (g : Graph n) (c : Counters n) (v : Fin n) : Counters n :=
  if c.seen v then c else
    ⟨write c.marked v true, notify (g.pred v) c.pending⟩

theorem seen_mark (g : Graph n) (c : Counters n) (v y : Fin n) :
    (mark g c v).seen y = true ↔ y = v ∨ c.seen y = true := by
  cases fresh : c.seen v with
  | false =>
    rw [mark, if_neg (by simp [fresh])]
    change read (write c.marked v true) y = true ↔ _
    rw [read_write]
    by_cases h : y = v <;> simp [h, Counters.seen]
  | true =>
    rw [mark, if_pos fresh]
    exact ⟨Or.inr, fun h => h.elim (fun eq => eq ▸ fresh) id⟩

/-- The stored marks are precisely the vertices delivered to the counter update. -/
theorem seen_marks (g : Graph n) (vs : List (Fin n)) (x : Fin n) :
    (vs.foldl (mark g) (start g)).seen x = true ↔ x ∈ vs := by
  have loop (xs : List (Fin n)) (c : Counters n) :
      (xs.foldl (mark g) c).seen x = true ↔ x ∈ xs ∨ c.seen x = true := by
    induction xs generalizing c with
    | nil => simp
    | cons v xs ih =>
      rw [List.foldl_cons, ih, seen_mark, List.mem_cons]
      simp only [or_assoc, or_left_comm, or_comm]
  simpa [start, Counters.seen, read] using loop vs (start g)

private theorem missing_split (seen : Fin n → Bool) (v : Fin n) (fresh : seen v = false)
    (vs : List (Fin n)) :
    missing seen vs = missing (fun y => if y = v then true else seen y) vs + vs.count v := by
  induction vs with
  | nil => rfl
  | cons a vs ih =>
    by_cases eq : a = v
    · subst a
      simp only [missing, fresh, Bool.false_eq_true, if_false, if_true, List.count_cons_self] at *
      omega
    · simp only [missing, if_neg eq, List.count_cons_of_ne eq]
      omega

theorem exact_mark (edges : List (Fin n × Fin n)) (c : Counters n) (v : Fin n)
    (h : Exact (build edges) c) : Exact (build edges) (mark (build edges) c v) := by
  cases fresh : c.seen v with
  | true => simpa [mark, fresh] using h
  | false =>
    intro x
    let g := build edges
    have eq := missing_split c.seen v fresh (g.succ x)
    have counts := build_counts edges x v
    have bal : (g.pred v).count x = (g.succ x).count v := counts.2.trans counts.1.symm
    have seen : (mark g c v).seen = fun y => if y = v then true else c.seen y := by
      funext y
      rw [mark, if_neg (by simp [fresh])]
      exact read_write c.marked v y true
    change (mark g c v).left x = missing (mark g c v).seen (g.succ x)
    rw [seen]
    simp only [mark, fresh, Bool.false_eq_true, if_false, Counters.left, notify_count, bal]
    change c.left x - (g.succ x).count v = _
    rw [show c.left x = missing c.seen (g.succ x) from h x, eq, Nat.add_sub_cancel]

/-- Arbitrary mark sequences, including repetitions, preserve exact counters. -/
theorem exact_marks (edges : List (Fin n × Fin n)) (vs : List (Fin n)) :
    Exact (build edges) (vs.foldl (mark (build edges)) (start (build edges))) := by
  have loop (xs : List (Fin n)) (c : Counters n) (hc : Exact (build edges) c) :
      Exact (build edges) (xs.foldl (mark (build edges)) c) := by
    induction xs generalizing c with
    | nil => exact hc
    | cons v xs ih => exact ih _ (exact_mark edges c v hc)
  exact loop vs _ (exact_start _)

theorem zero_iff (g : Graph n) (c : Counters n) (hc : Exact g c) (x : Fin n) :
    c.left x = 0 ↔ ∀ y ∈ g.succ x, c.seen y = true := by
  rw [hc x]
  generalize g.succ x = vs
  induction vs with
  | nil => simp [missing]
  | cons v vs ih => cases e : c.seen v <;> simp [missing, e, ih, List.mem_cons]

/-- At a universal vertex, zero pending is the successor test in the verified attractor. -/
theorem universal_eligible (g : Graph n) (c : Counters n) (hc : Exact g c)
    (todo : List (Fin n)) (agrees : ∀ y, c.seen y = true ↔ y ∉ todo)
    (owner target : Fin n → Bool) (x : Fin n) (h : owner x = false) :
    eligible g.succ owner target todo x = true ↔ target x = true ∨ c.left x = 0 := by
  simp only [eligible, h, Bool.false_eq_true, if_false, Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq, zero_iff g c hc x, agrees]

/-- The existential condition can also be decided from the pending count. -/
theorem some_iff (g : Graph n) (c : Counters n) (hc : Exact g c) (x : Fin n) :
    c.left x < (g.succ x).length ↔ ∃ y ∈ g.succ x, c.seen y = true := by
  rw [hc x]
  have bounded (xs : List (Fin n)) : missing c.seen xs ≤ xs.length := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih => cases e : c.seen a <;> simp [missing, e] <;> omega
  generalize g.succ x = xs
  induction xs with
  | nil => simp [missing]
  | cons a xs ih =>
    have bound := bounded xs
    have split : (∃ y ∈ a :: xs, c.seen y = true) ↔ c.seen a = true ∨ ∃ y ∈ xs, c.seen y = true := by
      constructor
      · rintro ⟨y, mem, hit⟩
        rcases List.mem_cons.mp mem with rfl | tail
        · exact Or.inl hit
        · exact Or.inr ⟨y,tail,hit⟩
      · rintro (hit | ⟨y,mem,hit⟩)
        · exact ⟨a,by simp,hit⟩
        · exact ⟨y,List.mem_cons_of_mem _ mem,hit⟩
    rw [propext split, ← propext ih]
    cases e : c.seen a <;> simp [missing, e] <;> omega

/-- Decrement and schedule each incoming occurrence in the same traversal. -/
private def deliver (xs : List (Fin n)) (a : Vector Nat n) (tail : List (Fin n)) :
    Vector Nat n × List (Fin n) :=
  match xs with
  | [] => (a,tail)
  | x :: rest =>
    let (b, next) := deliver rest (write a x (read a x - 1)) tail
    (b, x :: next)

private theorem deliver_eq (xs : List (Fin n)) (a : Vector Nat n) (tail : List (Fin n)) :
    deliver xs a tail = (notify xs a, xs ++ tail) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [deliver, notify, ih]

def propagate (g : Graph n) (c : Counters n) (v : Fin n) (tail : List (Fin n)) :
    Counters n × List (Fin n) :=
  let (p, next) := deliver (g.pred v) c.pending tail
  (⟨write c.marked v true, p⟩, next)

theorem propagate_eq (g : Graph n) (c : Counters n) (v : Fin n) (tail : List (Fin n))
    (fresh : c.seen v = false) :
    propagate g c v tail = (mark g c v, g.pred v ++ tail) := by
  simp [propagate, deliver_eq, mark, fresh]

/-- Two parallel edges from 0 to 1 and one loop at 0. -/
example :
    let g := build (n := 2) [(0,1),(0,1),(0,0)]
    let c := start g
    let d := mark g c 1
    [c.left 0, d.left 0, (mark g d 1).left 0, (mark g d 0).left 0] = [3,1,1,0] := by
  decide

end Indexed
end ATL.Attractor

namespace ATL.Attractor.Indexed

/-- A fresh notification removes one pending occurrence per matching
incoming record. This interface hides the implementation of notify. -/
theorem left_mark {n : Nat} (g : Graph n) (c : Counters n) (v x : Fin n)
    (fresh : c.seen v = false) :
    (mark g c v).left x = c.left x - (g.pred v).count x := by
  rw [mark,if_neg (by simp [fresh])]
  exact notify_count _ _ _

end ATL.Attractor.Indexed
