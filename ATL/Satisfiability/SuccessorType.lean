import ATL.Satisfiability.LocalType

/-! One-step compatibility of a type with a supplied CGS transition table and
successor labels. See the positive and negative next obligations in §4 of
Walther et al. -/
namespace ATL.TypeElimination
open InputFormula
variable {k p : Nat} {State : Type}

structure NextCompatible (G : Game (Fin k) State) (s : State)
    (parent : InputFormula k p → Prop) (labels : State → InputFormula k p → Prop) : Prop where
  positive : ∀ c a, parent (.next c a) → G.cpre (members c) (fun t => labels t a) s
  negative : ∀ c a, parent (.neg (.next c a)) → ∀ m : G.CoalitionMove (members c) s,
    ∃ j, G.Compatible (members c) s m j ∧ ¬ labels (G.next s j) a

private theorem blocking_iff (G : Game (Fin k) State) (s : State) (c : Vector Bool k)
    (P : State → Prop) :
    (¬ G.cpre (members c) P s) ↔ ∀ m : G.CoalitionMove (members c) s,
      ∃ j, G.Compatible (members c) s m j ∧ ¬ P (G.next s j) := by
  classical
  simp [Game.cpre]

theorem stateType_nextCompatible (M : Model (Fin k) State (Fin p)) (s : State)
    (root : InputFormula k p) :
    NextCompatible M.toGame s (stateType M s root) (fun t => stateType M t root) := by
  constructor
  · intro c a h
    obtain ⟨mem,win⟩ := h
    have inside := closure_closed root _ mem a (by simp [obligations])
    exact M.cpre_mono (members c) (fun _ yes => ⟨inside,yes⟩)
      ((M.satisfies_next_iff_cpre (members c) a.decode s).mp win)
  · intro c a h
    apply (blocking_iff M.toGame s c (fun t => stateType M t root a)).mp
    intro pre
    apply h.2
    exact (M.satisfies_next_iff_cpre (members c) a.decode s).mpr
      (M.cpre_mono (members c) (fun _ yes => yes.2) pre)

/-- In a local type the positive and negative clauses determine the membership
of every next formula in the closure, including ones omitted by the parent. -/
theorem next_mem_iff {root : InputFormula k p} {parent : InputFormula k p → Prop}
    {labels : State → InputFormula k p → Prop} {G : Game (Fin k) State} {s : State}
    (ht : IsType root parent) (hc : NextCompatible G s parent labels)
    (c : Vector Bool k) (a : InputFormula k p) (inside : .next c a ∈ closure root) :
    parent (.next c a) ↔ G.cpre (members c) (fun t => labels t a) s := by
  classical
  refine ⟨hc.positive c a, ?_⟩
  intro pre
  apply Classical.byContradiction
  intro absent
  have negIn := closure_closed root _ inside (.neg (.next c a)) (by simp [obligations])
  have pair : parent (.next c a) ↔ ¬ parent (.neg (.next c a)) := ht.rules _ negIn
  have neg : parent (.neg (.next c a)) := Classical.byContradiction (fun h => absent (pair.mpr h))
  exact (blocking_iff ..).mpr (hc.negative c a neg) pre

/-- Check every signed next obligation in the parent against the same table.
Other formulas are handled by the local type and eventuality conditions. -/
def checkNext {q : Nat} (S : FiniteCGS k q p) (s : Fin q)
    (parent : List (InputFormula k p)) (labels : Fin q → List (InputFormula k p)) : Bool :=
  parent.all fun
    | .next c a => S.cpreBool (fun i => c[i.val]) (fun t => decide (a ∈ labels t)) s
    | .neg (.next c a) => !(S.cpreBool (fun i => c[i.val]) (fun t => decide (a ∈ labels t)) s)
    | _ => true

theorem checkNext_correct {q : Nat} (S : FiniteCGS k q p) (s : Fin q)
    (parent : List (InputFormula k p)) (labels : Fin q → List (InputFormula k p)) :
    checkNext S s parent labels = true ↔
      NextCompatible S.toModel.toGame s (· ∈ parent) (fun t a => a ∈ labels t) := by
  have force (c : Vector Bool k) (a : InputFormula k p) :
      S.cpreBool (fun i => c[i.val]) (fun t => decide (a ∈ labels t)) s = true ↔
        S.toModel.cpre (members c) (fun t => a ∈ labels t) s := by
    change _ ↔ S.toModel.cpre (fun i => c[i.val] = true) (fun t => a ∈ labels t) s
    simpa only [decide_eq_true_eq] using
      S.cpreBool_correct (fun i => c[i.val]) (fun t => decide (a ∈ labels t)) s
  have block (c : Vector Bool k) (a : InputFormula k p) :
      (!(S.cpreBool (fun i => c[i.val]) (fun t => decide (a ∈ labels t)) s)) = true ↔
        ∀ m : S.toModel.CoalitionMove (members c) s, ∃ j,
          S.toModel.Compatible (members c) s m j ∧ a ∉ labels (S.toModel.next s j) := by
    have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
    exact (neg _).trans ((not_congr (force c a)).trans (blocking_iff ..))
  rw [checkNext, List.all_eq_true]
  constructor
  · intro all
    exact ⟨fun c a h => (force c a).mp (all (.next c a) h),
      fun c a h => (block c a).mp (all (.neg (.next c a)) h)⟩
  · intro compatible x hx
    cases x with
    | next c a => exact (force c a).mpr (compatible.positive c a hx)
    | neg x =>
      cases x with
      | next c a => exact (block c a).mpr (compatible.negative c a hx)
      | _ => rfl
    | _ => rfl

end ATL.TypeElimination
