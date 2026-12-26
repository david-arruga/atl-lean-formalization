import ATL.Complexity.ATSSNSATGame

/-! Local truth conditions for the reduction formula. A negative
verification node has only its marked middle successor. The middle
node violates the guard. On an absorbing pattern, strong until must
reach the target even when the guard holds forever. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p)

def Win (t : Nat) := (system x).toModel.Satisfies (psi m p t)
def Done (t : Nat) := (system x).toModel.Satisfies (goal (psi m p t))

theorem unfold_win (t : Nat) (s : State n p) :
    Win x (t+1) s ↔ Done x t s ∨
      (label x s 0 ≠ true ∧ (system x).toModel.cpre coalition (Win x (t+1)) s) :=
  (system x).toModel.reachUntil_unfold coalition
    ((system x).toModel.Satisfies (.neg (.atom 0)))
    ((system x).toModel.Satisfies (goal (psi m p t))) s

theorem done_iff (t : Nat) (s : State n p) :
    Done x t s ↔ label x s 1 = true ∨
      ∃ j, label x (resolve x s j) 0 = true ∧
        ∃ k, ¬ Win x t (resolve x (resolve x s j) k) := by
  unfold Done goal
  rw [Model.Satisfies,Model.satisfies_next_iff_cpre,Game.cpre_all_iff]
  apply or_congr Iff.rfl
  apply exists_congr
  intro j
  rw [Model.satisfies_conj,Model.satisfies_next_iff_cpre,Game.cpre_all_iff]
  rfl

theorem done_plain (t : Nat) (s : State n p)
    (no : ∀ j, label x (resolve x s j) 0 ≠ true) :
    Done x t s ↔ label x s 1 = true := by
  rw [done_iff]
  exact ⟨fun h => h.resolve_right fun ⟨j,e,_⟩ => no j e,fun h => .inl h⟩

theorem root_plain (r : Fin p) (j : Profile m n p) :
    label x (resolve x (.root r) j) 0 ≠ true := by
  have no (v : Var m p → Bool) (c : Challenge n p) :
      label x (land x r v c) 0 ≠ true := by
    cases c with
    | inl i => exact Bool.false_ne_true
    | inr i =>
      rw [land,sign]
      split <;> exact Bool.false_ne_true
  exact no (fun a => j (some a)) (test x r (j none))

theorem middle_loses (r : Fin p) (t : Nat) : ¬ Win x (t+1) (.middle r) := by
  rw [unfold_win,done_plain x t (.middle r) (fun _ => Bool.false_ne_true)]
  exact fun h => (h.resolve_left Bool.false_ne_true).1 rfl

theorem negative_iff (r : Fin p) (t : Nat) :
    Win x (t+1) (.negative r) ↔ ¬ Win x t (.root r) := by
  rw [unfold_win,done_iff]
  constructor
  · rintro ((hit | ⟨_,_,_,h⟩) | ⟨_,v,ok⟩)
    · exact False.elim (Bool.false_ne_true hit)
    · exact h
    · obtain ⟨j,e⟩ := (system x).toModel.exists_completion coalition (.negative r) v
      exact False.elim (middle_loses x r t (ok j e))
  · intro h
    let j : Profile m n p := play (fun _ => false) (.inl ⟨0,x.positive⟩)
    exact .inl (.inr ⟨j,rfl,j,h⟩)

theorem pattern_iff (r : Fin p) (j : Fin n) (b : Pattern) (t : Nat) :
    Win x (t+1) (.pattern r j b) ↔ marked x r j b := by
  have e : Done x t (.pattern r j b) ↔ marked x r j b :=
    (done_plain x t (.pattern r j b) (fun _ => Bool.false_ne_true)).trans (label_pattern x r j b)
  constructor
  · intro h
    obtain ⟨F,works⟩ := h
    obtain ⟨path,ok⟩ := (system x).toModel.outcome_nonempty coalition (.pattern r j b) F
    have stays (i : Nat) : path i = .pattern r j b := by
      induction i with
      | zero => exact ok.1
      | succ i ih =>
        obtain ⟨k,_,step⟩ := ok.2 i
        have id (k : Profile m n p) :
            resolve x (path i) k = .pattern r j b := by rw [ih]; rfl
        exact step.symm.trans (id k)
    obtain ⟨i,hit,_⟩ := works path ok
    apply e.mp
    rw [← stays i]
    exact hit
  · intro h
    exact (unfold_win ..).mpr (.inl (e.mpr h))

theorem root_iff (r : Fin p) (t : Nat) :
    Win x (t+1) (.root r) ↔
      ∃ v, (∀ j, marked x r j (bits x r j v)) ∧
        ∀ u : Fin p, u.val < r.val → Win x (t+1) (sign u (v (.inr u))) := by
  rw [unfold_win,done_plain x t _ (root_plain x r),root_step]
  simp only [pattern_iff]
  exact ⟨fun h => (h.resolve_left Bool.false_ne_true).2,
    fun h => .inr ⟨Bool.false_ne_true,h⟩⟩

end ATL.Complexity.ATSSNSAT
