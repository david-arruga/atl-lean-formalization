import ATL.Satisfiability.HintikkaRounds

/-! Finite bounds for simultaneous rounds. Repetitions in a covering list
are harmless. No monotonicity between unrelated inputs is needed. -/
namespace ATL.Hintikka.Tableau
namespace Rounds
variable {X : Type}

def iter (step : (X → Prop) → X → Prop) (start : X → Prop) : Nat → X → Prop
  | 0 => start
  | k+1 => step (iter step start k)

theorem constant {R : Nat → X → Prop} (next : ∀ i j, R i = R j → R (i+1) = R (j+1))
    {i : Nat} (h : R i = R (i+1)) {j : Nat} (le : i ≤ j) : R i = R j := by
  induction le with
  | refl => rfl
  | step _ ih => exact h.trans (next _ _ ih)

noncomputable def kept (l : List X) (D : X → Prop) : List X := by
  classical
  exact l.filter (fun x => decide (D x))

theorem mem {x : X} {D : X → Prop} {l : List X} :
    x ∈ kept l D ↔ x ∈ l ∧ D x := by
  classical
  simp [kept]

theorem strict (l : List X) (all : ∀ x, x ∈ l) {A B : X → Prop}
    (sub : ∀ x, B x → A x) (ne : A ≠ B) : (kept l B).length < (kept l A).length := by
  classical
  have eq : kept (kept l A) B = kept l B := by
    unfold kept
    rw [List.filter_filter]
    congr 1
    funext x
    by_cases h : B x
    · simp [h,sub x h]
    · simp [h]
  have s : (kept l B).Sublist (kept l A) := eq ▸
    (show (kept (kept l A) B).Sublist (kept l A) from List.filter_sublist)
  apply Nat.lt_of_not_ge
  intro le
  have e := s.eq_of_length_le le
  exact ne (funext fun x => propext ⟨fun h => (mem.mp
    (show x ∈ kept l B from e.symm ▸ mem.mpr ⟨all x,h⟩)).2,sub x⟩)

theorem stable (l : List X) (all : ∀ x, x ∈ l) (R : Nat → X → Prop)
    (next : ∀ i j, R i = R j → R (i+1) = R (j+1))
    (down : ∀ i x, R (i+1) x → R i x) (k : Nat) (bound : l.length ≤ k) :
    R k = R (k+1) := by
  apply Classical.byContradiction
  intro ne
  have diff (i : Nat) (le : i ≤ k) : R i ≠ R (i+1) :=
    fun e => ne ((constant next e le).symm.trans (constant next e (Nat.le.step le)))
  have count (j : Nat) (le : j ≤ k+1) : (kept l (R j)).length + j ≤ l.length := by
    induction j with
    | zero => exact List.length_filter_le _ _
    | succ i ih =>
      have := strict l all (down i) (diff i (by omega))
      have := ih (by omega)
      omega
  have := count (k+1) (Nat.le_refl _)
  omega

theorem rising (l : List X) (all : ∀ x, x ∈ l) (R : Nat → X → Prop)
    (next : ∀ i j, R i = R j → R (i+1) = R (j+1))
    (up : ∀ i x, R i x → R (i+1) x) (k : Nat) (bound : l.length ≤ k) :
    R k = R (k+1) := by
  let U := fun i x => ¬ R i x
  have rev (i j : Nat) (e : U i = U j) : R i = R j := by
    funext x
    have := congrFun e x
    simp [U] at this
    apply propext
    grind
  apply rev
  apply stable l all U _ (fun i x h a => h (up i x a)) k bound
  exact fun i j e => congrArg (fun D : X → Prop => fun x => ¬ D x) (next i j (rev i j e))

theorem bounded (l : List X) (all : ∀ x, x ∈ l) (R : Nat → X → Prop)
    (next : ∀ i j, R i = R j → R (i+1) = R (j+1))
    (up : ∀ i x, R i x → R (i+1) x) (k : Nat) (bound : l.length ≤ k)
    (x : X) : (∃ i, R i x) ↔ R k x := by
  refine ⟨fun ⟨i,h⟩ => ?_,fun h => ⟨k,h⟩⟩
  rcases Nat.le_total k i with le|le
  · rw [constant next (rising l all R next up k bound) le]
    exact h
  · clear bound
    induction le with
    | refl => exact h
    | step _ ih => exact up _ x ih

end Rounds
end ATL.Hintikka.Tableau
