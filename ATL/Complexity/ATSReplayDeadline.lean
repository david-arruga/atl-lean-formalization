import ATL.Complexity.ATSReplayLimit

/-! Exact semantics of the deadline wrapper. A completed simulation
preserves the answer and every source stack. An unfinished one rejects. -/
namespace ATL.Complexity.ATSStack.Program
variable {Q K : Type} (P : Program Q K Bool)

def Captures (x : State Q K Bool) (y : Limited Q K) : Prop :=
  match P.answer x.control with
  | none => P.limit.answer y.control = some false
  | some b => P.limit.answer y.control = some b ∧ ∀ k, y.stacks (some k) = x.stacks k

theorem deadline (t : Nat) (x : State Q K Bool) (s : List Bool) (i : Fin 17)
    (e : 17*s.length+i.val = t) :
    ∃ y, P.limit.Path (wrap x s i) (t+1) y ∧ P.Captures (P.runFrom x t) y := by
  induction t generalizing x s i with
  | zero =>
    have h : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have g : i = 0 := Fin.ext (by simp; omega)
    subst s i
    rw [runFrom]
    cases a : P.answer x.control with
    | none =>
      refine ⟨_,Path.step rfl,?_⟩
      rw [Captures,a]
      exact P.limit_reject a
    | some b =>
      refine ⟨_,(Path.refl _).mono (by omega),?_⟩
      rw [Captures,a]
      exact ⟨a,fun _ => rfl⟩
  | succ t ih =>
    cases a : P.answer x.control with
    | some b =>
      refine ⟨_,(Path.refl _).mono (by omega),?_⟩
      rw [P.frozen a,Captures,a]
      exact ⟨a,fun _ => rfl⟩
    | none =>
      rw [runFrom_step]
      by_cases h : 0 < i.val
      · obtain ⟨y,p,f⟩ := ih (P.tick x) s ⟨i.val-1,by omega⟩ (by dsimp; omega)
        exact ⟨y,((Path.step (P.limit_step a s i h)).trans p).mono (by omega),f⟩
      · have u : i = 0 := Fin.ext (by simp; omega)
        subst i
        cases s with
        | nil => simp at e
        | cons b s =>
          obtain ⟨y,p,f⟩ := ih (P.tick x) s 16 (by simp at e ⊢; omega)
          exact ⟨y,((Path.step (P.limit_next a b s)).trans p).mono (by omega),f⟩

theorem limited_run (w : List Bool) :
    ∃ y, P.limit.Path (P.limit.initial w) (17*(w.length+1)) y ∧
      P.Captures (P.run w (17*w.length+16)) y := by
  rw [P.limit_initial,← runFrom_initial,Nat.mul_add,Nat.mul_one]
  exact P.deadline _ _ _ _ rfl

end ATL.Complexity.ATSStack.Program
