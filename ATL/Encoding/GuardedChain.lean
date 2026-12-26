import ATL.Encoding.GuardedBoundary

/-! A one-atom chain distinguishes its locations at successive
temporal depths. The marked root has no transition constraint. -/
namespace ATL.Encoding.Guarded.Chain
variable {k q : Nat}

def previous (s : Fin (q+1)) : Fin (q+1) := ⟨s.val-1,by omega⟩

structure Marked (M : Model (Fin k) (Fin (q+1)) (Fin 1)) : Prop where
  mark : ∀ s, M.label s 0 ↔ s = 0
  step : ∀ s, s ≠ 0 → ∀ j, M.next s j = previous s

variable {M : Model (Fin k) (Fin (q+1)) (Fin 1)}

def marker : Nat → Formula (Fin k) (Fin 1)
  | 0 => .atom 0
  | n+1 => .next (fun _ => False) (marker n)

theorem distance (h : Marked M) (s : Fin (q+1)) (n : Nat) (le : n ≤ s.val) :
    M.Satisfies (marker n) s ↔ n = s.val := by
  induction n generalizing s with
  | zero =>
    change M.label s 0 ↔ _
    rw [h.mark]
    exact ⟨fun e => by subst s; rfl,fun e => Fin.ext e.symm⟩
  | succ n ih =>
    have p : s ≠ 0 := by intro e; subst s; exact Nat.not_succ_le_zero _ le
    have ne : ∀ a, Nonempty (M.Action s a) := M.actionNonempty s
    rw [marker,Model.satisfies_next_iff_cpre]
    have b : M.Satisfies (marker n) (previous s) ↔ n+1 = s.val := by
      rw [ih _ (by simp only [previous]; omega)]
      simp only [previous]; omega
    constructor
    · rintro ⟨m,v⟩
      let j : ∀ a, M.Action s a := fun a => Classical.choice (ne a)
      have f := v j (fun _ u => u.elim)
      rw [h.step s p j] at f
      exact b.mp f
    · intro v
      refine ⟨fun _ h => h.elim,?_⟩
      intro j _
      rw [h.step s p j]
      exact b.mpr v

theorem unique {T : Type} (N : Model (Fin k) T (Fin 1)) (w : Marked M)
    {R : Fin (q+1) → T → Prop} (b : M.AlternatingBisimulation N R)
    {s u : Fin (q+1)} {t : T} (a : R s t) (c : R u t) : s = u := by
  have v (n : Nat) (le : n ≤ s.val) (g : n ≤ u.val) : n = s.val ↔ n = u.val :=
    (distance w s n le).symm.trans ((b.satisfies_iff (marker n) a).trans
      ((b.satisfies_iff (marker n) c).symm.trans (distance w u n g)))
  apply Fin.ext
  rcases Nat.le_total s.val u.val with l | l
  · exact (v _ (Nat.le_refl _) l).mp rfl
  · exact ((v _ l (Nat.le_refl _)).mpr rfl).symm

end ATL.Encoding.Guarded.Chain
