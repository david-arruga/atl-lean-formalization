import ATL.Satisfiability.HintikkaSweep

/-! Order independence for a fixed choice of Next orders. The final set
is the largest subset of the E1 survivors passing both tests. This also
covers runs deleting single vertices and restarting the tests. -/
namespace ATL.Hintikka.Tableau.Orders
open Board
variable {n : Nat} {P : Type} {f : F n P} {p : P}
  {O : Orders f p} {A B : PoolOf f p} {l : List (Event n P)}

theorem marks_mono (sub : ∀ s, A s → B s) (e : Event n P) (k : Nat) (s : Node f p) :
    O.marks A e k s → O.marks B e k s := by
  induction k generalizing s with
  | zero => exact fun m => ⟨sub s m.1,m.2⟩
  | succ k ih =>
    rintro (m|⟨a,m⟩)
    · exact Or.inl (ih s m)
    refine Or.inr ⟨sub s a,fun v w => ?_⟩
    obtain ⟨t,u,d,h⟩ := m v w
    exact ⟨t,sub t u,d,ih t h⟩

structure SoundSet (O : Orders f p) (A : PoolOf f p) : Prop extends O.Stable A where
  marked : ∀ e s, A s → s.val e.formula → O.marks A e (capacity f) s

theorem final_sound (h : O.Agenda l) : O.SoundSet (O.final l) := by
  refine ⟨O.stable_final l,fun e s a d => ?_⟩
  have m := (h.2 e).mpr ⟨s,(O.stable_final l).initial _ a,d⟩
  have fix := (fixed_tests (O.termination l)).2 e m
  exact (show O.e3 e (O.final l) s from fix.symm ▸ a).2 d

namespace SoundSet
variable (h : O.SoundSet A)
include h

theorem keep2 (sub : ∀ s, A s → B s) (s : Node f p) (a : A s) : O.e2 B s := by
  refine ⟨sub s a,fun v => ?_⟩
  obtain ⟨t,b,d⟩ := h.serial s a v
  exact ⟨t,sub t b,d⟩

theorem keep3 (sub : ∀ s, A s → B s) (e : Event n P) (s : Node f p) (a : A s) :
    O.e3 e B s :=
  ⟨sub s a,fun d => marks_mono sub e _ s (h.marked e s a d)⟩

theorem keep_pass (sub : ∀ s, A s → B s) (jobs : List (Event n P)) :
    ∀ s, A s → O.pass jobs B s := by
  induction jobs generalizing B with
  | nil => exact sub
  | cons e l ih => exact ih (h.keep2 (h.keep3 sub e))

theorem greatest (jobs : List (Event n P)) : ∀ s, A s → O.final jobs s := by
  suffices ∀ i s, A s → O.stages jobs i s from this _
  intro i
  induction i with
  | zero => exact h.initial
  | succ k ih =>
    cases jobs with
    | nil => exact h.keep2 ih
    | cons e l => exact h.keep_pass ih (e :: l)

end SoundSet

theorem agenda_invariant {r : List (Event n P)} (h : O.Agenda l) (g : O.Agenda r) :
    O.final l = O.final r :=
  funext fun s => propext ⟨(final_sound h).greatest r s,(final_sound g).greatest l s⟩

/-- A legal batch may be any nonempty collection of currently justified
deletions. All witnesses are evaluated on the set before the batch. -/
structure Delete (O : Orders f p) (A B : PoolOf f p) : Prop where
  subset : ∀ s, B s → A s
  changed : A ≠ B
  reason : ∀ s, A s → ¬ B s → ¬ O.total A s ∨
    ∃ e : Event n P, s.val e.formula ∧ ¬ O.marks A e (capacity f) s

inductive Run (O : Orders f p) : Nat → PoolOf f p → Prop where
  | start : Run O 0 O.first
  | step {k A B} : Run O k A → O.Delete A B → Run O (k+1) B

variable {k : Nat}

theorem Run.invariant (r : O.Run k B) :
    (∀ s, B s → O.first s) ∧ ∀ A, O.SoundSet A → ∀ s, A s → B s := by
  induction r with
  | start => exact ⟨fun _ => id,fun _ h => h.initial⟩
  | @step i D E _ del ih =>
    refine ⟨fun s a => ih.1 s (del.subset s a),fun A h s a => ?_⟩
    have sub := ih.2 A h
    apply Classical.byContradiction
    intro b
    rcases del.reason s (sub s a) b with t|⟨e,d,m⟩
    · exact t (h.keep2 sub s a).2
    · exact m ((h.keep3 sub e s a).2 d)

theorem Run.bound (r : O.Run k A) : k ≤ capacity f := by
  obtain ⟨xs,b,c⟩ := nodes f p
  suffices (Rounds.kept xs A).length + k ≤ capacity f by omega
  induction r with
  | start => exact Nat.le_trans (List.length_filter_le _ _) b
  | step _ del ih =>
    have := Rounds.strict xs c del.subset del.changed
    omega

theorem Run.terminal (r : O.Run k A) (stop : ∀ B, ¬ O.Delete A B) (h : O.Agenda l) :
    A = O.final l := by
  have good (s : Node f p) (a : A s) :
      O.total A s ∧ ∀ e : Event n P, s.val e.formula → O.marks A e (capacity f) s := by
    apply Classical.byContradiction
    intro bad
    apply stop (fun t => A t ∧ t ≠ s)
    refine ⟨fun _ => And.left,fun eq => ?_,fun t d u => ?_⟩
    · exact (show A s ∧ s ≠ s from congrFun eq s ▸ a).2 rfl
    · have eq : t = s := Classical.byContradiction fun ne => u ⟨d,ne⟩
      subst t
      by_cases z : O.total A s
      · right
        apply Classical.byContradiction
        exact fun no => bad ⟨z,fun e b => Classical.byContradiction fun m => no ⟨e,b,m⟩⟩
      · exact Or.inl z
  have sound : O.SoundSet A :=
    ⟨⟨r.invariant.1,fun s a => (good s a).1⟩,fun e s a => (good s a).2 e⟩
  exact funext fun s => propext ⟨sound.greatest l s,r.invariant.2 _ (final_sound h) s⟩

end ATL.Hintikka.Tableau.Orders
