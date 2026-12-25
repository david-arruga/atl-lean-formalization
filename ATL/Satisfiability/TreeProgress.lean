import ATL.Satisfiability.TreeRuns

/-! Progress certificates for the semantic run. The rank is used only
to select a run. It is absent from the automaton and its acceptance test. -/
namespace ATL.TreeAutomaton
open FiniteClock
variable {n k p : Nat} (hk : 0 < k) (V : Tree n k p)

abbrev game := FinalTree.regularTree (n := n) hk V

theorem finite_image : (game hk V).ImageFinite := by
  intro x
  refine ⟨(List.finRange (k ^ n)).map (· :: x), fun j => ?_⟩
  exact List.mem_map.mpr ⟨MoveTable.childIndex j, List.mem_finRange _, rfl⟩

theorem positive_modal (A : Fin n → Prop) (Y : Addr n k → Prop) (x : Addr n k) :
    modal (k := k) A false (fun d => Y (d :: x)) ↔ (game hk V).cpre A Y x := Iff.rfl

theorem negative_modal (A : Fin n → Prop) (Y : Addr n k → Prop) (x : Addr n k) :
    modal (k := k) A true (fun d => Y (d :: x)) ↔ (game hk V).dpre A Y x := by
  rw [Game.dpre_iff, Game.not_cpre_compl_iff_responses]
  exact Iff.rfl

def holds (x : Addr n k) (b : Bool) (f : Form n p) : Prop :=
  if b then ¬ (game hk V).Satisfies f x else (game hk V).Satisfies f x

def budget (x : Addr n k) : Bool → Form n p → Nat → Prop
  | false, .until A f g, m =>
    (game hk V).untilLayer A ((game hk V).Satisfies f) ((game hk V).Satisfies g) m x
  | true, .always A f, m =>
    ¬ releaseLayer (game hk V).toGame A (fun _ => False) ((game hk V).Satisfies f) m x
  | _, _, _ => True

variable {hk V} {x : Addr n k} {b : Bool} {f : Form n p}

theorem has_budget (h : holds hk V x b f) : ∃ m, budget hk V x b f m := by
  cases b <;> cases f <;> try exact ⟨0, trivial⟩
  · exact ((game hk V).reachUntil_iff_exists_layer (finite_image hk V) _ _ _ x).mp h
  · exact Classical.not_forall.mp (fun all => h
      ((safe_iff_all_clocks _ _ (finite_image hk V) _ x).mpr all))

variable (hk V x b f)
noncomputable def rank : Nat :=
  open Classical in
  if e : ∃ m, budget hk V x b f m then (least e).choose else 0

variable {hk V x b f}
theorem rank_ok (h : holds hk V x b f) : budget hk V x b f (rank hk V x b f) := by
  rw [rank, dif_pos (has_budget h)]
  exact (least (has_budget h)).choose_spec.1

theorem rank_le {m} (h : budget hk V x b f m) : rank hk V x b f ≤ m := by
  have e : ∃ j, budget hk V x b f j := ⟨_, h⟩
  rw [rank, dif_pos e]
  exact (least e).choose_spec.2 _ h

/-- Edges on a persistent eventuality must decrease the local deadline. -/
def good (hk : 0 < k) (V : Tree n k p) (x : Addr n k) (b : Bool) (f : Form n p) :
    Requests n k p := fun d c g =>
  holds hk V (d :: x) c g ∧
  (g.nodeCount < f.nodeCount ∨ (g = f ∧ c = b ∧
    (invariant b f ∨ rank hk V (d :: x) c g < rank hk V x b f)))

private theorem smaller {g : Form n p} {c : Bool} (lt : g.nodeCount < f.nodeCount)
    (h : delta (V x) (good hk V x c g) c g) :
    delta (V x) (good hk V x b f) c g := by
  apply delta_mono _ h
  rintro d e z _ ⟨hz, down | ⟨rfl, _⟩⟩
  · exact ⟨hz, .inl (Nat.lt_trans down lt)⟩
  · exact ⟨hz, .inl lt⟩

private theorem next_step {A : Fin n → Prop} {g : Form n p}
    (h : holds hk V x b (.next A g)) :
    delta (V x) (good hk V x b (.next A g)) b (.next A g) := by
  rw [delta]
  apply modal_mono (R := fun d => holds hk V (d :: x) b g)
  · exact fun d hd => ⟨hd, .inl (Nat.lt_succ_self _)⟩
  cases b
  · exact (positive_modal hk V A _ x).mpr
      (((game hk V).strategic_next_iff_cpre A x ((game hk V).Satisfies g)).mp h)
  · apply (negative_modal hk V A (fun y => ¬ (game hk V).Satisfies g y) x).mpr
    apply ((game hk V).not_cpre_iff_dpre ..).mp
    exact fun win => h (((game hk V).strategic_next_iff_cpre A x _).mpr win)

private theorem fail_safety {A : Fin n → Prop} {g : Form n p}
    (h : holds hk V x true (.always A g)) :
    holds hk V x true g ∨
      modal A true (fun d => good hk V x true (.always A g) d true (.always A g)) := by
  by_cases now : (game hk V).Satisfies g x
  · right
    let M := game hk V
    let L := releaseLayer M.toGame A (fun _ => False) (M.Satisfies g)
    have fail : ¬ L (rank hk V x true (.always A g)) x := rank_ok h
    cases e : rank hk V x true (.always A g) with
    | zero => rw [e] at fail; exact (fail now).elim
    | succ m =>
      rw [e] at fail
      have no : ¬ M.cpre A (L m) x := fun step =>
        fail ((always_succ M.toGame A _ m x).mpr ⟨now, step⟩)
      apply modal_mono _ ((negative_modal hk V A (fun y => ¬ L m y) x).mpr
        ((M.not_cpre_iff_dpre ..).mp no))
      intro d bad
      have less : rank hk V (d :: x) true (.always A g) ≤ m := rank_le bad
      refine ⟨?_, .inr ⟨rfl, rfl, .inr (e.symm ▸ Nat.lt_succ_of_le less)⟩⟩
      exact fun safe => bad ((safe_iff_all_clocks M.toGame A (finite_image hk V)
        (M.Satisfies g) _).mp safe m)
  · exact .inl now

private theorem reach_target {A : Fin n → Prop} {g t : Form n p}
    (h : holds hk V x false (.until A g t)) :
    holds hk V x false t ∨ (holds hk V x false g ∧
      modal A false (fun d => good hk V x false (.until A g t) d false (.until A g t))) := by
  let M := game hk V
  let L := M.untilLayer A (M.Satisfies g) (M.Satisfies t)
  have win : L (rank hk V x false (.until A g t)) x := rank_ok h
  cases e : rank hk V x false (.until A g t) with
  | zero => rw [e] at win; exact .inl win
  | succ m =>
    rw [e] at win
    rcases win with hit | ⟨guard, step⟩
    · exact .inl hit
    refine .inr ⟨guard, ?_⟩
    apply modal_mono _ ((positive_modal hk V A (L m) x).mpr step)
    intro d reached
    have less : rank hk V (d :: x) false (.until A g t) ≤ m := rank_le reached
    refine ⟨?_, .inr ⟨rfl, rfl, .inr (e.symm ▸ Nat.lt_succ_of_le less)⟩⟩
    exact (M.reachUntil_iff_exists_layer (finite_image hk V) A _ _ _).mpr ⟨m, reached⟩

/-- At every true signed obligation the progressing requests satisfy
the transition. The recursive Boolean tests are made at this very node. -/
theorem progress (h : holds hk V x b f) : delta (V x) (good hk V x b f) b f := by
  let M := game hk V
  induction f generalizing b with
  | atom a => cases b <;> exact h
  | neg g ih =>
    rw [delta]
    apply smaller (Nat.lt_succ_self _)
    apply ih
    cases b
    · exact h
    · exact Classical.byContradiction h
  | next A g => exact next_step h
  | disj g t ih jh =>
    have l : g.nodeCount < (Formula.disj g t).nodeCount := by simp [Formula.nodeCount]; omega
    have r : t.nodeCount < (Formula.disj g t).nodeCount := by simp [Formula.nodeCount]; omega
    cases b
    · rcases h with left | right
      · exact Or.inl (smaller l (ih (b := false) left))
      · exact Or.inr (smaller r (jh (b := false) right))
    · exact And.intro (smaller l (ih (b := true) (fun y => h (.inl y))))
        (smaller r (jh (b := true) (fun y => h (.inr y))))
  | always A g ih =>
    cases b
    · obtain ⟨now, step⟩ := M.safe_postfixed (C := A) (P := M.Satisfies g) h
      rw [delta]
      refine ⟨smaller (Nat.lt_succ_self _) (ih (b := false) now), ?_⟩
      exact modal_mono (fun _ win => ⟨win, .inr ⟨rfl, rfl, .inl trivial⟩⟩)
        ((positive_modal hk V A (M.safe A (M.Satisfies g)) x).mpr step)
    · rw [delta]
      exact Or.imp_left (fun bad => smaller (Nat.lt_succ_self _) (ih bad)) (fail_safety h)
  | «until» A g t ih jh =>
    have l : g.nodeCount < (Formula.until A g t).nodeCount := by simp [Formula.nodeCount]; omega
    have r : t.nodeCount < (Formula.until A g t).nodeCount := by simp [Formula.nodeCount]; omega
    cases b
    · rw [delta]
      rcases reach_target h with hit | ⟨guard, step⟩
      · exact .inl (smaller r (jh hit))
      · exact .inr ⟨smaller l (ih guard), step⟩
    · rw [delta]
      obtain ⟨miss, avoid⟩ := ((M.not_reachUntil_greatest A (M.Satisfies g)
        (M.Satisfies t)).1 x).mp h
      refine ⟨smaller r (jh (b := true) miss), ?_⟩
      rcases avoid with bad | reply
      · exact .inl (smaller l (ih (b := true) bad))
      · exact .inr (modal_mono (fun _ lose => ⟨lose, .inr ⟨rfl, rfl, .inl trivial⟩⟩)
          ((negative_modal hk V A (fun y => ¬ M.reachUntil A (M.Satisfies g)
            (M.Satisfies t) y) x).mpr reply))

end ATL.TreeAutomaton
