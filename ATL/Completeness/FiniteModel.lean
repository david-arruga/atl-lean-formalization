import ATL.Completeness.FiniteComponents

/-! Finite model existence and finite completeness for classical ATL. -/
namespace ATL
open NormalForm.ExtendedClosure

/-- Satisfaction in any concurrent model entails syntactic consistency. -/
theorem Model.consistent_of_satisfies {Agent State Atom : Type} (M : Model Agent State Atom)
    {f : Formula Agent Atom} {s : State} (h : M.Satisfies f s) (base : Atom) : Consistent base f :=
  fun refutes => refutes.sound_model M s h

namespace FinalTree.Folded

/-- Theorem 46, with an explicit finite state type. Agents have a fixed
finite nonempty menu in the witness; the original model may be infinite. -/
theorem finite_model_of_satisfies {State Atom : Type} {n : Nat} (p : Atom)
    {f : Formula (Fin n) Atom} (M : Model (Fin n) State Atom) {s} (satisfied : M.Satisfies f s) :
    ∃ t, (model p f.normalize).Satisfies f t := by
  obtain ⟨g, root⟩ := tree_model_exists p f (M.consistent_of_satisfies satisfied p)
  exact ⟨state g [], (satisfies_state g [] f).mp root⟩

/-- AHK's finite transition table for the folded model, in the existing
enumerated signature. Every encoded state has exactly moveBound x actions
per agent. -/
noncomputable def table {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (x : NormalForm (Fin n) (Fin atoms)) : FiniteCGS n (stateCount p x) atoms where
  players_pos := players
  label := valuation
  moveCount _ _ := moveBound x
  moves_pos _ _ := hk x
  transition := transition

end FinalTree.Folded

theorem finiteSatisfiable_of_consistent {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    {f : Formula (Fin n) (Fin atoms)} (hc : Consistent p f) : FiniteSatisfiable f := by
  obtain ⟨g, root⟩ := FinalTree.tree_model_exists p f hc
  exact ⟨_, FinalTree.Folded.table players p f.normalize, FinalTree.Folded.state g [],
    (FinalTree.Folded.satisfies_state g [] f).mp root⟩

/-- The finite model property in the AHK signature. Only the witness has
to use a finite state space and finite move menus. -/
theorem finiteSatisfiable_of_satisfies {State : Type} {n atoms : Nat} (players : 0 < n)
    (p : Fin atoms) (M : Model (Fin n) State (Fin atoms)) {f : Formula (Fin n) (Fin atoms)}
    {s : State} (h : M.Satisfies f s) : FiniteSatisfiable f :=
  finiteSatisfiable_of_consistent players p (M.consistent_of_satisfies h p)

theorem finiteSatisfiable_iff_consistent {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (f : Formula (Fin n) (Fin atoms)) : FiniteSatisfiable f ↔ Consistent p f :=
  ⟨fun h => h.consistent p, finiteSatisfiable_of_consistent players p⟩

/-- Finite completeness and soundness with the original FiniteValid predicate. -/
theorem finiteValid_iff_derivable {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    (f : Formula (Fin n) (Fin atoms)) : FiniteValid f ↔ Derivable p f := by
  cases n with
  | zero => contradiction
  | succ n => exact ⟨(finiteCompleteness_iff_modelExistence p).mpr
      (fun _ => finiteSatisfiable_of_consistent players p) f, Derivable.sound⟩

/-- A formula without a derivation fails at a state of a finite AHK table. -/
theorem finite_countermodel_of_not_derivable {n atoms : Nat} (players : 0 < n) (p : Fin atoms)
    {f : Formula (Fin n) (Fin atoms)} (h : ¬ Derivable p f) :
    ∃ q, ∃ S : FiniteCGS n q atoms, ∃ s, ¬ S.toModel.Satisfies f s := by
  classical
  have invalid := fun valid => h ((finiteValid_iff_derivable players p f).mp valid)
  unfold FiniteValid at invalid
  exact Classical.byContradiction fun none => invalid fun S s =>
    Classical.byContradiction fun refutes => none ⟨_, S, s, refutes⟩

end ATL
