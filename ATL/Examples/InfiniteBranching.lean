import ATL.Model.ImageFinitePositional

/-! GKR18, Example 3.11. The environment chooses a delay at the root.
Every branch visits the diagonal, with no common finite deadline. -/
namespace ATL.Examples.InfiniteBranching

inductive Site where
  | root
  | branch (delay time : Nat)

open Site

def diagonal : Site → Prop
  | root => False
  | branch i j => i = j

def model : Model Unit Site Unit where
  Action
    | root, _ => Nat
    | branch .., _ => Unit
  actionNonempty s _ := by
    cases s with
    | root => exact ⟨0⟩
    | branch => exact ⟨()⟩
  next
    | root, j => branch (j ()) 0
    | branch i t, _ => branch i (t+1)
  label s _ := diagonal s

abbrev nobody : Unit → Prop := fun _ => False

private theorem branch_trace {F : model.Strategy nobody} {u : Nat → Site}
    (out : model.Outcome nobody root F u) {i : Nat} (first : u 1 = branch i 0) :
    ∀ n, u (n+1) = branch i n := by
  intro n
  induction n with
  | zero => exact first
  | succ n ih =>
    obtain ⟨j, _, step⟩ := out.2 (n+1)
    have advance (s : Site) (move : (a : Unit) → model.Action s a)
        (eq : s = branch i n) : model.next s move = branch i (n+1) := by
      subst s
      rfl
    exact step.symm.trans (advance _ j ih)

/-- The empty coalition enforces eventuality in ordinary ATL. -/
theorem eventual :
    model.Satisfies (.eventually () nobody (.atom ())) root := by
  rw [model.satisfies_eventually_iff]
  refine ⟨fun _ _ _ h => h.elim, fun u hu => ?_⟩
  obtain ⟨j, _, step⟩ := model.outcome_first hu
  let i : Nat := j ()
  refine ⟨i+1, ?_⟩
  rw [branch_trace hu (i := i) step.symm i]
  exact Eq.refl i

/-- Even after the strategy and deadline are fixed, one play can delay the
first hit until exactly the following step. -/
theorem delay_after (F : model.Strategy nobody) (n : Nat) :
    ∃ u, model.Outcome nobody root F u ∧ diagonal (u (n+1)) ∧ ∀ j ≤ n, ¬ diagonal (u j) := by
  have move : model.moveOutcome nobody root (F [] root) (branch n 0) :=
    ⟨fun _ => n, fun _ h => h.elim, rfl⟩
  obtain ⟨u, out, first⟩ := model.extend_first F move
  have trace := branch_trace out first
  refine ⟨u, out, by rw [trace]; exact Eq.refl n, ?_⟩
  intro j hj
  cases j with
  | zero => rw [out.1]; exact fun h => h
  | succ j =>
    rw [trace]
    change n ≠ j
    omega

/-- Consequently the union of finite reachability layers misses the root. -/
theorem no_finite_layer (n : Nat) :
    ¬ model.untilLayer nobody (fun _ => True) diagonal n root := by
  intro layer
  obtain ⟨move, win⟩ := model.untilLayer_positional nobody (fun _ => True) diagonal
  obtain ⟨u, out, _, avoid⟩ := delay_after (fun _ => move) n
  obtain ⟨i, le, hit, _⟩ := win n root layer u out
  exact avoid i le hit

theorem not_imageFinite : ¬ model.ImageFinite := by
  intro finite
  have reach : model.reachUntil nobody (fun _ => True) diagonal root := by
    obtain ⟨F, win⟩ := (model.satisfies_eventually_iff ..).mp eventual
    refine ⟨F, fun u out => ?_⟩
    obtain ⟨i, hit⟩ := win u out
    exact ⟨i, hit, fun _ _ => trivial⟩
  obtain ⟨n, layer⟩ := (model.reachUntil_iff_exists_layer finite _ _ _ root).mp reach
  exact no_finite_layer n layer

end ATL.Examples.InfiniteBranching
