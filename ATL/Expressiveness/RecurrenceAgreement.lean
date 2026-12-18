import ATL.Expressiveness.RecurrenceGraph

/-! A formula is constant on sufficiently high quiet states, and separately
on sufficiently high pulses. Only one more level is needed per modality. -/
namespace ATL.Recurrence
variable {n k : Nat} {P Q : State n → Prop}

def Stable (k : Nat) (P : State n → Prop) :=
  ∀ (b : Bool) (i j : Level n), k ≤ i.val → k ≤ j.val → (P (b,i) ↔ P (b,j))

theorem Stable.raise {l : Nat} (h : Stable k P) (le : k ≤ l) : Stable l P :=
  fun b i j hi hj => h b i j (Nat.le_trans le hi) (Nat.le_trans le hj)

/-- Move a high successor down to the shared threshold. Every lower
successor is available unchanged. -/
theorem match_step (h : Stable k P) {i j : Level n} (hj : k < j.val)
    {t : State n} (_ht : edge (false,i) t) :
    ∃ u, edge (false,j) u ∧ (P t ↔ P u) := by
  obtain ⟨b,l⟩ := t
  by_cases lo : l.val < k
  · exact ⟨(b,l), ⟨by dsimp; omega, fun _ => .inl (by dsimp; omega)⟩, Iff.rfl⟩
  · let r : Level n := ⟨k, by omega⟩
    exact ⟨(b,r), ⟨Nat.le_of_lt hj, fun _ => .inl hj⟩, h b l r (by omega) (Nat.le_refl _)⟩

theorem ex_agree (h : Stable k P) {i j : Level n} (hi : k < i.val) (hj : k < j.val) :
    EX P (false,i) ↔ EX P (false,j) := by
  constructor
  · rintro ⟨_, e, hit⟩
    obtain ⟨_, step, same⟩ := match_step h hj e
    exact ⟨_, step, same.mp hit⟩
  · rintro ⟨_, e, hit⟩
    obtain ⟨_, step, same⟩ := match_step h hi e
    exact ⟨_, step, same.mp hit⟩

theorem ax_agree (h : Stable k P) {i j : Level n} (hi : k < i.val) (hj : k < j.val) :
    AX P (false,i) ↔ AX P (false,j) := by
  constructor
  · intro all _ e
    obtain ⟨_, step, same⟩ := match_step h hi e
    exact same.mpr (all _ step)
  · intro all _ e
    obtain ⟨_, step, same⟩ := match_step h hj e
    exact same.mpr (all _ step)

private theorem sides (C : Unit → Prop) : C = (fun _ => True) ∨ C = (fun _ => False) := by
  by_cases hc : C ()
  · exact .inl (funext fun a => propext ⟨fun _ => trivial, fun _ => by cases a; exact hc⟩)
  · exact .inr (funext fun a => propext ⟨by cases a; exact hc, False.elim⟩)

theorem Stable.next (h : Stable k P) (C : Unit → Prop) :
    Stable (k+1) ((model n).cpre C P) := by
  intro b i j hi hj
  cases b
  · rcases sides C with rfl | rfl
    · rw [ex, ex]; exact ex_agree h hi hj
    · rw [ax, ax]; exact ax_agree h hi hj
  · rw [pulse_pre, pulse_pre]
    exact h false i j (by omega) (by omega)

theorem Stable.always (h : Stable k P) (C : Unit → Prop) :
    Stable (k+1) ((model n).safe C P) := by
  intro b i j hi hj
  have same := h false i j (by omega) (by omega)
  have quiet : (model n).safe C P (false,i) ↔ (model n).safe C P (false,j) := by
    rcases sides C with rfl | rfl
    · rw [eg, eg]; exact same
    · rw [ag, ag]; exact ax_agree h hi hj
  cases b
  · exact quiet
  · rw [Game.safe_unfold, Game.safe_unfold _ _ _ (true,j), pulse_pre, pulse_pre]
    exact and_congr (h true i j (by omega) (by omega)) quiet

theorem Stable.strongUntil (h : Stable k P) (g : Stable k Q) (C : Unit → Prop) :
    Stable (k+1) ((model n).reachUntil C P Q) := by
  intro b i j hi hj
  have hp := h false i j (by omega) (by omega)
  have hq := g false i j (by omega) (by omega)
  have quiet : (model n).reachUntil C P Q (false,i) ↔ (model n).reachUntil C P Q (false,j) := by
    rcases sides C with rfl | rfl
    · rw [eu, eu]; exact or_congr hq (and_congr hp (ex_agree g hi hj))
    · rw [au, au]; exact hq
  cases b
  · exact quiet
  · rw [Game.reachUntil_unfold, Game.reachUntil_unfold _ _ _ _ (true,j)]
    unfold Game.untilStep
    rw [pulse_pre, pulse_pre]
    exact or_congr (g true i j (by omega) (by omega))
      (and_congr (h true i j (by omega) (by omega)) quiet)

theorem agreement (f : Formula Unit Unit) :
    Stable f.nodeCount ((model n).Satisfies f) := by
  induction f with
  | atom => exact fun _ _ _ _ _ => Iff.rfl
  | neg f ih =>
    intro b i j hi hj
    simp only [Formula.nodeCount] at hi hj
    exact not_congr (ih b i j (by omega) (by omega))
  | disj f g ih jh =>
    intro b i j hi hj
    simp only [Formula.nodeCount] at hi hj
    exact or_congr (ih b i j (by omega) (by omega)) (jh b i j (by omega) (by omega))
  | next C f ih =>
    have eq : (model n).Satisfies (.next C f) = (model n).cpre C ((model n).Satisfies f) :=
      funext fun _ => propext ((model n).satisfies_next_iff_cpre ..)
    rw [eq, Formula.nodeCount]
    exact ih.next C
  | always C f ih => exact ih.always C
  | «until» C f g ih jh =>
    exact (ih.raise (Nat.le_add_right _ g.nodeCount)).strongUntil
      (jh.raise (Nat.le_add_left _ _)) C

end ATL.Recurrence
