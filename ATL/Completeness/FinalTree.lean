import ATL.Completeness.Eventualities

/-! The final tree of Goranko and van Drimmelen, Definition 40. An address
is a list of profiles, newest first. The cursor holds the remaining subtree
and the number of the next component to open. Opening it identifies its
root with the current leaf, without consuming an extra game move. -/
namespace ATL.FinalTree
open NormalForm NormalForm.ExtendedClosure LabelledTree
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}

abbrev Joint (x : NormalForm (Fin n) Atom) := Profile n (moveBound x)
abbrev Tree (p : Atom) (x : NormalForm (Fin n) Atom) := LabelledTree (Joint x) (Gamma p x)
abbrev Address (x : NormalForm (Fin n) Atom) := List (Joint x)
abbrev hk (x : NormalForm (Fin n) Atom) : 0 < moveBound x := Nat.zero_lt_succ _

noncomputable def agenda (x : NormalForm (Fin n) Atom) :=
  x.generators.filter (fun e => e.fulfilment.isSome)

noncomputable def turn (x : NormalForm (Fin n) Atom) (r : Nat) :=
  (agenda x)[r % (agenda x).length]?

theorem turn_eventual {r : Nat} {e} (h : turn x r = some e) : e.fulfilment.isSome := by
  obtain ⟨_, hm⟩ := List.getElem?_eq_some_iff.mp h
  exact (List.mem_filter.mp (hm ▸ List.getElem_mem .. : e ∈ agenda x)).2

/-- Each listed eventuality recurs at or after every component number. -/
theorem turn_returns {e} (mem : e ∈ agenda x) (start : Nat) :
    ∃ d, turn x (start + d) = some e := by
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  let m := (agenda x).length
  have pos : 0 < m := by dsimp [m]; omega
  have large : start ≤ start * m + i := by
    have := Nat.mul_le_mul_left start (show 1 ≤ m from pos)
    simpa using Nat.le_trans this (Nat.le_add_right _ i)
  refine ⟨start * m + i - start, ?_⟩
  have sum : start + (start * m + i - start) = start * m + i := by omega
  unfold turn
  rw [sum, Nat.mul_add_mod_of_lt (by exact hi), List.getElem?_eq_getElem hi, eq]

noncomputable def children (p : Atom) (x : NormalForm (Fin n) Atom) (r : Nat) (g : Gamma p x) :
    Joint x → Tree p x :=
  match h : turn x r with
  | none => fun j => .leaf ((maximal_successors g).choose j)
  | some e => (component_exists p x e (turn_eventual h) g).choose

theorem empty_agenda_children (empty : agenda x = []) (r) (g : Gamma p x) (j : Joint x) :
    children p x r g j = .leaf ((maximal_successors g).choose j) := by
  have ht : turn x r = none := by simp [turn, empty]
  have eq : children p x r g = fun u => .leaf ((maximal_successors g).choose u) := by
    unfold children
    split
    · rfl
    · grind
  exact congrFun eq j

theorem component_local (r) (g : Gamma p x) :
    LocallyConsistent (hk x) displays (.fork g (children p x r g)) := by
  unfold children
  split
  · exact ⟨(maximal_successors g).choose_spec, fun _ => trivial⟩
  · rename_i e he
    exact (component_exists p x e (turn_eventual he) g).choose_spec.1

theorem component_realizes {r e} (selected : turn x r = some e) {g : Gamma p x} (he : displays g e) :
    Realizes (hk x) displays (.fork g (children p x r g)) e := by
  unfold children
  split
  · grind
  · rename_i f heq
    have eq : f = e := Option.some.inj (heq.symm.trans selected)
    subst f
    exact (component_exists p x e (turn_eventual selected) g).choose_spec.2.1 he

abbrev Cursor (p : Atom) (x : NormalForm (Fin n) Atom) := Nat × Tree p x

noncomputable def advance : Cursor p x → Joint x → Cursor p x
  | (r, .leaf g), j => (r + 1, children p x r g j)
  | (r, .fork _ b), j => (r, b j)

noncomputable def atNode (initial : Gamma p x) : Address x → Cursor p x
  | [] => (0, .leaf initial)
  | j :: a => advance (atNode initial a) j

noncomputable def label (initial : Gamma p x) (a : Address x) := (atNode initial a).2.root

theorem subtree_local (initial : Gamma p x) (a : Address x) :
    LocallyConsistent (hk x) displays (atNode initial a).2 := by
  induction a with
  | nil => trivial
  | cons j a ih =>
    change LocallyConsistent _ _ (advance (atNode initial a) j).2
    cases eq : atNode initial a with
    | mk r t =>
      rw [eq] at ih
      cases t with
      | leaf g => exact (component_local r g).2 j
      | fork g b => exact ih.2 j

theorem local_at (initial : Gamma p x) (a : Address x) :
    LocalConditions (MoveTable.game n _ (hk x)) none (displays (label initial a))
      (fun j => displays (label initial (j :: a))) := by
  have h := subtree_local initial a
  unfold label
  simp only [atNode]
  cases eq : atNode initial a with
  | mk r t =>
    rw [eq] at h
    cases t with
    | leaf g => exact (component_local r g).1
    | fork g b => exact h.1

/-- A consistent input can be put in the root label. -/
theorem initial_exists (p : Atom) (x : NormalForm (Fin n) Atom) (hc : Consistent p x.toFormula) :
    ∃ g : Gamma p x, displays (label g []) x := by
  have gen : x ∈ x.generators := (mem_generators ..).mpr (.inl
    ((closure_closed x).sub x (by cases x <;> simp [subformulas])))
  obtain ⟨g, inc⟩ := extend_consequences hc x
  refine ⟨g, gen, inc _ (.taut _ (fun v => ?_))⟩
  by_cases h : Formula.propEval v x.toFormula
  · exact Or.inr ((eval_generator ..).mpr h)
  · exact Or.inl h

end ATL.FinalTree
