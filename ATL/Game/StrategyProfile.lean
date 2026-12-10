import ATL.Game.StrategyUnion

/-! Completing a fixed coalition strategy by a strategy for its complement.
All strategies observe state histories, as in AHK §3.2. -/
namespace ATL.Game
variable {Agent State : Type} (G : Game Agent State) {A : Agent → Prop}

/-- At each history a strategy for each side fixes every player's action. -/
private theorem full_step_unique (F : G.Strategy A) (H : G.Strategy (fun a => ¬ A a))
    (xs : List State) (s : State) {u v : State}
    (hu : G.moveOutcome _ s (G.unionStrategy F H xs s) u)
    (hv : G.moveOutcome _ s (G.unionStrategy F H xs s) v) : u = v := by
  classical
  obtain ⟨j,hj,rfl⟩ := hu
  obtain ⟨k,hk,rfl⟩ := hv
  have eq : j = k := funext fun a => (hj a (Classical.em (A a))).trans (hk a (Classical.em (A a))).symm
  rw [eq]

theorem profile_outcome_unique (F : G.Strategy A) (H : G.Strategy (fun a => ¬ A a))
    {s u v} (hu : G.Outcome _ s (G.unionStrategy F H) u)
    (hv : G.Outcome _ s (G.unionStrategy F H) v) : u = v := by
  have same (i : Nat) : past u i = past v i ∧ u i = v i := by
    induction i with
    | zero => exact ⟨rfl, hu.1.trans hv.1.symm⟩
    | succ i ih =>
      have step := hu.2 i
      rw [ih.1, ih.2] at step
      exact ⟨by simp only [past, ih.1, ih.2], G.full_step_unique F H _ _ step (hv.2 i)⟩
  exact funext fun i => (same i).2

/-- The unique play of the two complementary strategies from s. -/
noncomputable def profilePlay (F : G.Strategy A) (H : G.Strategy (fun a => ¬ A a)) (s : State) :=
  (G.outcome_nonempty _ s (G.unionStrategy F H)).choose

theorem profilePlay_outcome (F : G.Strategy A) (H : G.Strategy (fun a => ¬ A a)) (s : State) :
    G.Outcome _ s (G.unionStrategy F H) (G.profilePlay F H s) :=
  (G.outcome_nonempty _ s (G.unionStrategy F H)).choose_spec

/-- Every outcome of F has an opponent strategy realising that very play. -/
theorem outcome_iff_exists_profilePlay (F : G.Strategy A) (s : State) (u : Nat → State) :
    G.Outcome A s F u ↔ ∃ H : G.Strategy (fun a => ¬ A a), G.profilePlay F H s = u := by
  classical
  constructor
  · intro out
    let j (i : Nat) := (out.2 i).choose
    have spec (i : Nat) := (out.2 i).choose_spec
    let H : G.Strategy (fun a => ¬ A a) := fun xs t a _ =>
      if h : u xs.length = t then h ▸ j xs.length a else Classical.choice (G.actionNonempty t a)
    refine ⟨H,G.profile_outcome_unique F H (G.profilePlay_outcome F H s) ⟨out.1, fun i => ?_⟩⟩
    refine ⟨j i, (G.compatible_union_iff F H _ _ (fun a ha hn => (hn ha).elim) _).mpr
      ⟨(spec i).1, ?_⟩, (spec i).2⟩
    intro a ha
    have same (n : Nat) (time : n = i) (e : u n = u i) : j i a = e ▸ j n a := by
      subst n
      rfl
    simp [H, past_length]
    exact same _ (past_length u i) _
  · rintro ⟨H,rfl⟩
    exact (G.outcome_union_implies F H (fun _ _ a ha hn => (hn ha).elim) (G.profilePlay_outcome F H s)).1

end ATL.Game

namespace ATL.Model

/-- The coalition commits to one strategy before quantifying over the opposition. -/
theorem enforces_iff_all_opponent_strategies {Agent State Atom : Type} (M : Model Agent State Atom)
    (A : Agent → Prop) (s : State) (P : (Nat → State) → Prop) :
    M.Enforces A s P ↔ ∃ F : M.Strategy A, ∀ H : M.Strategy (fun a => ¬ A a), P (M.profilePlay F H s) := by
  constructor
  · rintro ⟨F,wins⟩
    exact ⟨F,fun H => wins _ ((M.outcome_iff_exists_profilePlay F s _).mpr ⟨H,rfl⟩)⟩
  · rintro ⟨F,wins⟩
    refine ⟨F,fun path out => ?_⟩
    obtain ⟨H,rfl⟩ := (M.outcome_iff_exists_profilePlay F s path).mp out
    exact wins H

end ATL.Model
