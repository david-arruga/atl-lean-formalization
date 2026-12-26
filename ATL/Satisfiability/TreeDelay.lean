import ATL.Satisfiability.AlternatingTree

/-! A reachable occurrence in a Büchi run has a finite bound on the
number of consecutive nonaccepting occurrences from there. Unreachable
parts of a graph presentation need not have this property. -/
namespace ATL.AlternatingTree
variable {L Q : Type} {d : Nat} {M : Machine L Q d} {V : List (Fin d) → L}

theorem finite_max {X : Type} (xs : List X) (R : X → Prop) (P : X → Nat → Prop)
    (grow : ∀ x i j, i ≤ j → P x i → P x j)
    (each : ∀ x ∈ xs, R x → ∃ i, P x i) :
    ∃ k, ∀ x ∈ xs, R x → P x k := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨k,b⟩ := ih (fun y m => each y (.tail _ m))
    by_cases h : R x
    · obtain ⟨j,a⟩ := each x List.mem_cons_self h
      refine ⟨max j k,?_⟩
      intro y m u
      rcases List.mem_cons.mp m with rfl|e
      · exact grow _ _ _ (Nat.le_max_left ..) a
      · exact grow _ _ _ (Nat.le_max_right ..) (b y e u)
    · exact ⟨k,fun y m u => b y ((List.mem_cons.mp m).resolve_left
        (fun e => h (e ▸ u))) u⟩

namespace Run
variable (r : Run M V)

inductive Seen : r.Node → Prop where
  | start : Seen r.root
  | step {x y} : Seen x → r.edge x y → Seen y

def delay : Nat → r.Node → Prop
  | 0, x => M.accepting (r.label x)
  | k+1, x => M.accepting (r.label x) ∨ ∀ y, r.edge x y → delay k y

theorem delay_up {i j : Nat} (le : i ≤ j) (x : r.Node) (a : r.delay i x) : r.delay j x := by
  induction i generalizing x j with
  | zero =>
    cases j with
    | zero => exact a
    | succ j => exact Or.inl a
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      rw [delay] at a ⊢
      exact a.imp_right fun b y h => ih (Nat.le_of_succ_le_succ le) y (b y h)

def children (x : r.Node) := (r.pick x).attach.map fun z => r.child x z.val z.property

theorem child_iff (x y : r.Node) : y ∈ r.children x ↔ r.edge x y := by
  constructor
  · intro h
    obtain ⟨z,_,e⟩ := List.mem_map.mp h
    exact ⟨_,z.property,e⟩
  · rintro ⟨z,h,rfl⟩
    exact List.mem_map.mpr ⟨⟨z,h⟩,List.mem_attach _ _,rfl⟩

def late (x : r.Node) := ¬ ∃ k, r.delay k x

theorem escape (x : r.Node) (a : r.late x) : ∃ y, r.edge x y ∧ r.late y := by
  apply Classical.byContradiction
  intro bad
  have each (y : r.Node) (_ : y ∈ r.children x) (h : r.edge x y) : ∃ k, r.delay k y :=
    Classical.byContradiction fun e => bad ⟨y,h,e⟩
  obtain ⟨k,g⟩ := finite_max (r.children x) (r.edge x) (fun y i => r.delay i y)
    (fun y _ _ le => r.delay_up le y) each
  exact a ⟨k+1,Or.inr fun y h => g y ((r.child_iff x y).mpr h) h⟩

def recurs (x : r.Node) := ∀ u : Nat → r.Node, u 0 = x →
  (∀ i, r.edge (u i) (u (i+1))) → ∀ i, ∃ j, i ≤ j ∧ M.accepting (r.label (u j))

theorem suffix (h : r.Buchi) {x : r.Node} (s : r.Seen x) : r.recurs x := by
  induction s with
  | start => exact h
  | @step x y _ b ih =>
    intro u a f i
    let v : Nat → r.Node := fun j => Nat.casesOn j x u
    have ed (j : Nat) : r.edge (v j) (v (j+1)) := by
      cases j with
      | zero => exact (show r.edge x (u 0) by rw [a]; exact b)
      | succ j => exact f j
    obtain ⟨j,le,g⟩ := ih v rfl ed (i+1)
    cases j with
    | zero => contradiction
    | succ j => exact ⟨j,Nat.le_of_succ_le_succ le,g⟩

theorem bounded (h : r.Buchi) {x : r.Node} (s : r.Seen x) : ∃ k, r.delay k x := by
  apply Classical.byContradiction
  intro bad
  let X := {y // r.late y}
  let next (y : X) : X := ⟨_,(r.escape y.val y.property).choose_spec.2⟩
  let path : Nat → X := fun i => Nat.rec ⟨x,bad⟩ (fun _ z => next z) i
  have edges (i : Nat) : r.edge (path i).val (path (i+1)).val :=
    (r.escape _ (path i).property).choose_spec.1
  obtain ⟨j,_,a⟩ := r.suffix h s (fun i => (path i).val) rfl edges 0
  exact (path j).property ⟨0,a⟩

end Run
end ATL.AlternatingTree
