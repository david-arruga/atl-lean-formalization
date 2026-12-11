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
      simpa [remove] using Nat.lt_succ_of_le (List.length_filter_le (fun u => decide (u ≠ v)) xs)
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
  let f (w : V) := decide (w ∉ remove v todo)
  let g (w : V) := decide (w ∉ todo)
  have both (xs : List V) (eq : ∀ w ∈ xs, f w = g w) :
      xs.all f = xs.all g ∧ xs.any f = xs.any g := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons a xs ih =>
      have tail := ih (fun w hw => eq w (List.mem_cons_of_mem _ hw))
      simp [eq a (by simp), tail.1, tail.2]
  have laws := both (succ x) same
  unfold eligible
  cases owner x <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact congrArg (fun b => target x || b) laws.1
  · exact congrArg (fun b => target x || b) laws.2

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
decreasing_by
  all_goals subst_vars
  all_goals first | exact Prod.Lex.left _ _ (remove_lt _ _ (by assumption)) | exact Prod.Lex.right _ (Nat.lt_succ_self _)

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
  refine ⟨hs x, G.reachUntil_induction C (fun _ => True) T (fun v => v ∉ remaining vertices succ pred owner target) ?_⟩
  rintro v (hit | ⟨_, pre⟩) hv
  · exact hc v hv ((law _ v).mpr (.inl hit))
  · exact hc v hv ((law _ v).mpr (.inr pre))

end ATL.Attractor

namespace ATL.FiniteCGS
open Game.MoveArena
variable {k q p : Nat} (S : FiniteCGS k q p) (A : Fin k → Prop)
private abbrev N := Node S.toModel.toGame A

private def successors {V : Type} [DecidableEq V] (es : List (V × V)) (x : V) :=
  (es.filter fun e => decide (e.1 = x)).map Prod.snd
private def predecessors {V : Type} [DecidableEq V] (es : List (V × V)) (y : V) :=
  (es.filter fun e => decide (e.2 = y)).map Prod.fst

private theorem succ_mem {V : Type} [DecidableEq V] (es : List (V × V)) (x y : V) :
    y ∈ successors es x ↔ (x,y) ∈ es := by
  constructor
  · rintro h
    unfold successors at h
    obtain ⟨⟨a,b⟩, hp, hy⟩ := List.mem_map.mp h
    obtain ⟨mem, eq⟩ := List.mem_filter.mp hp
    have e : a = x := of_decide_eq_true eq
    change b = y at hy
    subst x
    subst y
    exact mem
  · intro h
    exact List.mem_map.mpr ⟨(x,y), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

private def owns {G : Game (Fin k) (Fin q)} {C : Fin k → Prop} : Node G C → Bool
  | .original _ => true
  | .pending _ _ => false

private def goal {G : Game (Fin k) (Fin q)} {C : Fin k → Prop} (T : Fin q → Bool) : Node G C → Bool
  | .original s => T s
  | .pending _ _ => false

/-- Compare pending proposals on the agents that belong to A. -/
instance nodeDecidableEq [DecidablePred A] : DecidableEq (Node S.toModel.toGame A) := by
  intro x y
  cases x with
  | original s =>
    cases y with
    | original t => exact decidable_of_iff (s = t) (by simp)
    | pending t n => exact isFalse (by intro h; cases h)
  | pending s m =>
    cases y with
    | original t => exact isFalse (by intro h; cases h)
    | pending t n =>
      if h : s = t then
        subst t
        let code (r : S.toModel.CoalitionMove A s) (a : Fin k) : Nat :=
          if ha : A a then (show Fin (S.moveCount s a) from r a ha).val else 0
        apply decidable_of_iff (∀ a, code m a = code n a)
        constructor
        · intro agree
          have eq : m = n := funext fun a => funext fun ha => by
            apply Fin.ext
            simpa only [code, dif_pos ha] using agree a
          rw [eq]
        · intro eq
          cases eq
          exact fun _ => rfl
      else
        exact isFalse (fun eq => h (by cases eq; rfl))

variable [DecidableEq (Node S.toModel.toGame A)]

/-- Backward propagation over the explicit edges, starting at an original state. -/
def attractorCheck (T : Fin q → Bool) (s : Fin q) : Bool :=
  let es := S.arenaEdgeList A
  decide (Node.original s ∉ Attractor.remaining (es.map Prod.fst)
    (successors es) (predecessors es) owns (goal T))

theorem attractorCheck_correct (T : Fin q → Bool) (s : Fin q) :
    S.attractorCheck A T s = true ↔ S.toModel.reachUntil A (fun _ => True) (fun v => T v = true) s := by
  let B := arena S.toModel.toGame A
  let es := S.arenaEdgeList A
  have adj (x y : S.N A) : y ∈ successors es x ↔ B.Edge x y :=
    (succ_mem es x y).trans (S.mem_arenaEdgeList A x y)
  have covers (x : S.N A) : x ∈ es.map Prod.fst := by
    let j (a : Bool) := Classical.choice (B.actionNonempty x a)
    exact List.mem_map.mpr ⟨(x,B.next x j), (S.mem_arenaEdgeList A x _).mpr ⟨j,rfl⟩, rfl⟩
  have reverse (x y : S.N A) (h : y ∈ successors es x) : x ∈ predecessors es y :=
    List.mem_map.mpr ⟨(x,y), List.mem_filter.mpr ⟨(succ_mem es x y).mp h, by simp⟩, rfl⟩
  have step (P : S.N A → Prop) (x : S.N A) : B.cpre protagonist P x ↔
      if owns x then ∃ y ∈ successors es x, P y else ∀ y ∈ successors es x, P y := by
    cases x with
    | original t =>
      have ctrl : B.Controls (.original t) false := fun _ _ h => congrArg (Node.pending t) h
      rw [ctrl.cpre_of_member (C := protagonist) rfl]
      change _ ↔ ∃ y ∈ successors es (.original t), P y
      constructor
      · rintro ⟨j,h⟩
        exact ⟨_, (adj _ _).mpr ⟨j,rfl⟩, h⟩
      · rintro ⟨y,h,hy⟩
        obtain ⟨j,rfl⟩ := (adj _ _).mp h
        exact ⟨j,hy⟩
    | pending t m =>
      have ctrl : B.Controls (.pending t m) true := fun _ _ h =>
        congrArg (fun r : {u // S.toModel.moveOutcome A t m u} => Node.original r.val) h
      rw [ctrl.cpre_of_nonmember (C := protagonist) (by decide : ¬ protagonist true)]
      change _ ↔ ∀ y ∈ successors es (.pending t m), P y
      constructor
      · intro all y hy
        obtain ⟨j,rfl⟩ := (adj _ _).mp hy
        exact all j
      · exact fun all j => all _ ((adj _ _).mpr ⟨j,rfl⟩)
  have targets : (fun x : S.N A => goal T x = true) =
      liftRegion S.toModel.toGame A (fun v => T v = true) False := by
    funext x
    cases x <;> simp [goal, liftRegion]
  unfold attractorCheck
  rw [decide_eq_true_eq]
  exact (Attractor.remaining_correct B protagonist _ covers _ _ owns (goal T) reverse step (.original s)).trans
    (by rw [targets]; exact (eventually_iff S.toModel.toGame A _ s).symm)

end ATL.FiniteCGS
