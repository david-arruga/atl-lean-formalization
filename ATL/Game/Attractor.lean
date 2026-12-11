import ATL.Model.FiniteMoveArena

/-! Backward propagation for finite turn-based reachability. Vertices can be
scheduled repeatedly; only a newly marked vertex schedules its predecessors. -/
namespace ATL.Attractor
variable {V : Type} [DecidableEq V]

private def remove (v : V) (xs : List V) := xs.filter fun u => decide (u ≠ v)

private theorem remove_lt (v : V) (xs : List V) (h : v ∈ xs) :
    (remove v xs).length < xs.length := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    by_cases eq : a = v
    · subst a
      simp only [remove, ne_eq, not_true_eq_false, decide_false, List.filter_cons_of_neg,
        List.length_cons] at *
      exact Nat.lt_succ_of_le (List.length_filter_le ..)
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [remove, eq] using ih mem

/-- At existential vertices one marked successor suffices. At universal
vertices every successor must be marked. Targets are eligible immediately. -/
def eligible (succ : V → List V) (owner target : V → Bool) (todo : List V) (v : V) : Bool :=
  target v || (if owner v then (succ v).any fun w => decide (w ∉ todo)
               else (succ v).all fun w => decide (w ∉ todo))

private def run (succ pred : V → List V) (owner target : V → Bool)
    (todo queue : List V) : List V :=
  match queue with
  | [] => todo
  | v :: tail =>
    if h : v ∈ todo then
      if eligible succ owner target todo v then
        run succ pred owner target (remove v todo) (pred v ++ tail)
      else run succ pred owner target todo tail
    else run succ pred owner target todo tail
termination_by (todo.length, queue.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (remove_lt _ _ h) | exact Prod.Lex.right _ (by simp)

/-- The returned list is the unmarked region. Membership in its complement
is the winning test. Supply all vertices and forward/reverse adjacency. -/
def remaining (vertices : List V) (succ pred : V → List V) (owner target : V → Bool) :=
  run succ pred owner target vertices vertices

private theorem local_change (succ : V → List V) (owner target : V → Bool)
    (todo : List V) (v x : V) (hn : v ∉ succ x) :
    eligible succ owner target (remove v todo) x = eligible succ owner target todo x := by
  have same (w : V) (hw : w ∈ succ x) :
      decide (w ∉ remove v todo) = decide (w ∉ todo) := by
    have ne : w ≠ v := fun eq => hn (eq ▸ hw)
    simp [remove, ne]
  unfold eligible
  cases owner x <;> simp only [Bool.false_eq_true, if_false, if_true]
  · rw [List.all_congr same]
  · rw [List.any_congr same]

/-- Every mark is justified and the final region is closed. The scheduling
invariant says that every eligible unmarked vertex is waiting to be tested. -/
private theorem run_spec (succ pred : V → List V) (owner target : V → Bool)
    (reverse : ∀ x y, y ∈ succ x → x ∈ pred y)
    (W : V → Prop)
    (sound : ∀ todo, (∀ x, x ∉ todo → W x) → ∀ x, eligible succ owner target todo x = true → W x)
    (todo queue : List V)
    (marked : ∀ x, x ∉ todo → W x)
    (waiting : ∀ x, x ∈ todo → eligible succ owner target todo x = true → x ∈ queue) :
    let rest := run succ pred owner target todo queue
    (∀ x, x ∉ rest → W x) ∧ (∀ x, x ∈ rest → eligible succ owner target rest x ≠ true) := by
  cases queue with
  | nil =>
    rw [run]
    exact ⟨marked, fun x hx he => List.not_mem_nil (waiting x hx he)⟩
  | cons v tail =>
    rw [run]
    split <;> rename_i hv
    · split <;> rename_i he
      · apply run_spec succ pred owner target reverse W sound
        · intro x hx
          by_cases eq : x = v
          · exact eq ▸ sound todo marked v he
          · exact marked x (by simpa [remove, eq] using hx)
        · intro x hx enabled
          obtain ⟨old, ne⟩ : x ∈ todo ∧ x ≠ v := by simpa [remove] using hx
          apply List.mem_append.mpr
          by_cases affected : v ∈ succ x
          · exact Or.inl (reverse x v affected)
          · rw [local_change succ owner target todo v x affected] at enabled
            exact Or.inr ((List.mem_cons.mp (waiting x old enabled)).resolve_left ne)
      · exact run_spec succ pred owner target reverse W sound todo tail marked
          (fun x hx enabled => (List.mem_cons.mp (waiting x hx enabled)).resolve_left
            (fun eq => he (eq ▸ enabled)))
    · exact run_spec succ pred owner target reverse W sound todo tail marked
        (fun x hx enabled => (List.mem_cons.mp (waiting x hx enabled)).resolve_left
          (fun eq => hv (eq ▸ hx)))
termination_by (todo.length, queue.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (remove_lt _ _ hv) | exact Prod.Lex.right _ (by simp)

variable {Agent : Type} (G : Game Agent V)

/-- An adjacency presentation of the strategic predecessor suffices to
identify the computed attractor with infinite-play reachability. -/
theorem remaining_correct (C : Agent → Prop) (vertices : List V) (covers : ∀ x, x ∈ vertices)
    (succ pred : V → List V) (owner target : V → Bool)
    (reverse : ∀ x y, y ∈ succ x → x ∈ pred y)
    (step : ∀ (P : V → Prop) x, G.cpre C P x ↔
      if owner x then ∃ y ∈ succ x, P y else ∀ y ∈ succ x, P y) (x : V) :
    x ∉ remaining vertices succ pred owner target ↔ G.reachUntil C (fun _ => True) (fun v => target v = true) x := by
  let T := fun v => target v = true
  let W := G.reachUntil C (fun _ => True) T
  have law (todo : List V) (v : V) : eligible succ owner target todo v = true ↔
      T v ∨ G.cpre C (fun y => y ∉ todo) v := by
    rw [step]
    cases e : owner v <;> simp [eligible, e, T, List.all_eq_true, List.any_eq_true]
  have addMark (todo : List V) (marked : ∀ v, v ∉ todo → W v) (v : V)
      (h : eligible succ owner target todo v = true) : W v := by
    apply (G.reachUntil_unfold C (fun _ => True) T v).mpr
    exact ((law todo v).mp h).elim Or.inl (fun hp => Or.inr ⟨trivial, G.cpre_mono C marked hp⟩)
  obtain ⟨hs, hc⟩ := run_spec succ pred owner target reverse W addMark vertices vertices
    (fun v hn => (hn (covers v)).elim) (fun _ h _ => h)
  refine ⟨hs x, G.reachUntil_induction C (fun _ => True) T _ ?_⟩
  rintro v (hit | ⟨_, pre⟩) hv
  · exact hc v hv ((law _ v).mpr (.inl hit))
  · exact hc v hv ((law _ v).mpr (.inr pre))

end ATL.Attractor
