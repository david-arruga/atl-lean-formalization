import ATL.Completeness.Truth
import ATL.Model.Transfer

/-! The finite cyclic model of Goranko and van Drimmelen, §4.5.
Keep the remaining labelled subtree and the index of the next component
modulo the schedule period. The finite carrier below also enumerates
unreachable pairs; its size is not a minimal-model bound. -/
namespace ATL.FinalTree.Folded
open NormalForm NormalForm.ExtendedClosure LabelledTree
variable {n : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}

private noncomputable def period (x : NormalForm (Fin n) Atom) := max 1 (agenda x).length
private theorem period_pos (x : NormalForm (Fin n) Atom) : 0 < period x := Nat.le_max_left ..

private abbrev Phase (x : NormalForm (Fin n) Atom) := Fin (period x)
private noncomputable def phase (x : NormalForm (Fin n) Atom) (r : Nat) : Phase x :=
  ⟨r % period x, Nat.mod_lt _ (period_pos _)⟩

private theorem phase_turn (x : NormalForm (Fin n) Atom) (r : Nat) :
    turn x (phase x r).val = turn x r := by
  by_cases empty : (agenda x).length = 0
  · have nil := List.length_eq_zero_iff.mp empty
    simp [turn, nil]
  · have eq : period x = (agenda x).length := Nat.max_eq_right (by omega)
    simp [turn, phase, eq]

private theorem phase_children (r : Nat) (g : Gamma p x) :
    children p x (phase x r).val g = children p x r g := by
  unfold children
  split <;> split
  all_goals first | rfl | (have := phase_turn x r; grind)

private noncomputable def profiles (x : NormalForm (Fin n) Atom) : List (Joint x) :=
  (List.finRange (moveBound x ^ n)).map (MoveTable.profileOfIndex (hk x))

private theorem mem_profiles (j : Joint x) : j ∈ profiles x :=
  List.mem_map.mpr ⟨MoveTable.childIndex j, List.mem_finRange _, MoveTable.profile_index (hk x) j⟩

private noncomputable def subtrees : Tree p x → List (Tree p x)
  | .leaf g => [.leaf g]
  | .fork g b => .fork g b :: (profiles x).flatMap (fun j => subtrees (b j))

private theorem mem_subtrees (t : Tree p x) : t ∈ subtrees t := by cases t <;> simp [subtrees]

private theorem child_subtree (t : Tree p x) {g b} (atFork : LabelledTree.fork g b ∈ subtrees t)
    (j : Joint x) : b j ∈ subtrees t := by
  induction t with
  | leaf => simp [subtrees] at atFork
  | fork v c ih =>
    rcases List.mem_cons.mp atFork with eq | inside
    · cases eq
      exact .tail _ (List.mem_flatMap.mpr ⟨j, mem_profiles j, mem_subtrees _⟩)
    · obtain ⟨u, hu, there⟩ := List.mem_flatMap.mp inside
      exact .tail _ (List.mem_flatMap.mpr ⟨u, hu, ih u there⟩)

private noncomputable def labels (p : Atom) (x : NormalForm (Fin n) Atom) := (gamma_finite p x).choose

private noncomputable def forest (p : Atom) (x : NormalForm (Fin n) Atom) : List (Tree p x) :=
  (labels p x).map LabelledTree.leaf ++ (List.finRange (period x)).flatMap fun r =>
    (labels p x).flatMap fun g => subtrees (.fork g (children p x r.val g))

private theorem leaf_mem (g : Gamma p x) : .leaf g ∈ forest p x :=
  List.mem_append_left _ (List.mem_map.mpr ⟨g, (gamma_finite p x).choose_spec g, rfl⟩)

private theorem component_mem (r : Phase x) (g : Gamma p x) :
    .fork g (children p x r.val g) ∈ forest p x :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨g, (gamma_finite p x).choose_spec g, mem_subtrees _⟩⟩)

private theorem child_mem {g b} (mem : LabelledTree.fork g b ∈ forest p x) (j : Joint x) :
    b j ∈ forest p x := by
  rcases List.mem_append.mp mem with leaf | part
  · obtain ⟨_, _, eq⟩ := List.mem_map.mp leaf
    contradiction
  · obtain ⟨r, hr, part⟩ := List.mem_flatMap.mp part
    obtain ⟨u, hu, part⟩ := List.mem_flatMap.mp part
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr
      ⟨u, hu, child_subtree _ part j⟩⟩)

private abbrev Cell (p : Atom) (x : NormalForm (Fin n) Atom) := Phase x × Tree p x
private noncomputable def cells (p : Atom) (x : NormalForm (Fin n) Atom) :=
  (List.finRange (period x)).flatMap fun r => (forest p x).map (r, ·)

private theorem in_cells (r : Phase x) (t : Tree p x) : (r,t) ∈ cells p x ↔ t ∈ forest p x := by
  simp [cells, List.mem_finRange]

private noncomputable def step : Cell p x → Joint x → Cell p x
  | (r, .leaf g), j => (phase x (r.val + 1), children p x r.val g j)
  | (r, .fork _ b), j => (r, b j)

private theorem step_closed (c : Cell p x) (mem : c ∈ cells p x) (j : Joint x) :
    step c j ∈ cells p x := by
  obtain ⟨r,t⟩ := c
  cases t with
  | leaf g => exact (in_cells ..).mpr (child_mem (component_mem r g) j)
  | fork g b => exact (in_cells ..).mpr (child_mem ((in_cells ..).mp mem) j)

private noncomputable def foldCursor (c : Cursor p x) : Cell p x := (phase x c.1, c.2)

private theorem commute (c : Cursor p x) (j : Joint x) :
    foldCursor (advance c j) = step (foldCursor c) j := by
  obtain ⟨r,t⟩ := c
  cases t with
  | fork => rfl
  | leaf g =>
    change (phase x (r+1), children p x r g j) = (phase x ((phase x r).val+1), children p x (phase x r).val g j)
    rw [phase_children]
    exact congrArg (fun z => (z, _)) (Fin.ext (by simp [phase, Nat.mod_add_mod]))

private theorem folded_mem (g : Gamma p x) (a : Address x) :
    foldCursor (atNode g a) ∈ cells p x := by
  induction a with
  | nil => exact (in_cells ..).mpr (leaf_mem g)
  | cons j a ih => exact commute (atNode g a) j ▸ step_closed _ ih j

noncomputable def stateCount (p : Atom) (x : NormalForm (Fin n) Atom) := (cells p x).length

private noncomputable def number (c : Cell p x) (mem : c ∈ cells p x) : Fin (stateCount p x) := by
  classical exact ⟨(cells p x).idxOf c, List.idxOf_lt_length_of_mem mem⟩

private noncomputable def cell (s : Fin (stateCount p x)) : Cell p x := (cells p x)[s.val]'s.isLt

private theorem decode (c : Cell p x) (mem : c ∈ cells p x) : cell (number c mem) = c := by
  classical exact List.getElem_idxOf ..

noncomputable def state (g : Gamma p x) (a : Address x) : Fin (stateCount p x) :=
  number _ (folded_mem g a)

noncomputable def transition (s : Fin (stateCount p x)) (j : Joint x) : Fin (stateCount p x) :=
  number (step (cell s) j) (step_closed _ (List.getElem_mem ..) j)

noncomputable def valuation (s : Fin (stateCount p x)) (z : Atom) :=
  displays (cell s).2.root (.atom false z)

theorem transition_state (g : Gamma p x) (a : Address x) (j : Joint x) :
    transition (state g a) j = state g (j :: a) := by
  have eq : step (cell (state g a)) j = foldCursor (atNode g (j :: a)) := by
    change step (cell (number _ (folded_mem g a))) j = foldCursor (advance (atNode g a) j)
    rw [decode, commute]
  apply Fin.ext
  classical
  exact congrArg (fun c => (cells p x).idxOf c) eq

noncomputable def model (p : Atom) (x : NormalForm (Fin n) Atom) : Model (Fin n) (Fin (stateCount p x)) Atom :=
  Model.ofTransition (Act := Fin (moveBound x)) ⟨⟨0,hk x⟩⟩ transition valuation

/-- At every projected history, folding preserves the truth of every ATL
formula, including formulas outside the closure used to construct the model. -/
theorem satisfies_state (g : Gamma p x) (a : Address x) (f : Formula (Fin n) Atom) :
    (FinalTree.model g).Satisfies f a ↔ (model p x).Satisfies f (state g a) := by
  apply Model.satisfies_of_transition_relation (Act := Fin (moveBound x)) ⟨⟨0,hk x⟩⟩
    (σ := fun a j => j :: a) (δ := transition) (U := fun a z => Has g (.atom false z) a)
    (V := valuation) (fun a s => state g a = s) _ _ f rfl
  · rintro a _ rfl j
    exact (transition_state g a j).symm
  · rintro a _ rfl z
    simp only [valuation, state, decode]
    rfl

end ATL.FinalTree.Folded
