import ATL.Satisfiability.TypeClosure

/-! Walther et al., Definition 4.2. Local consistency conditions for a
state label over the extended closure. -/
namespace ATL.TypeElimination
open InputFormula
variable {k p : Nat}

def localRule (S : InputFormula k p → Prop) : InputFormula k p → Prop
  | f@(.disj a b) => S f ↔ S a ∨ S b
  | f@(.neg a) => S a ↔ ¬ S f
  | f@(.always c a) => S f ↔ S a ∧ S (.next c f)
  | f@(.until c a b) => S f ↔ S b ∨ (S a ∧ S (.next c f))
  | .atom _ | .next .. => True

structure IsType (root : InputFormula k p) (S : InputFormula k p → Prop) : Prop where
  subset : ∀ x, S x → x ∈ closure root
  rules : ∀ x ∈ closure root, localRule S x

private instance ruleDecision (row : List (InputFormula k p)) (x : InputFormula k p) :
    Decidable (localRule (· ∈ row) x) := by cases x <;> unfold localRule <;> infer_instance

/-- All locally consistent selections from the closure, including labels
in which the input formula itself is false. -/
def types (root : InputFormula k p) : List (List (InputFormula k p)) :=
  let domain := closure root
  (subsets domain).filter fun row => domain.all fun x => decide (localRule (· ∈ row) x)

theorem isType_of_mem {root : InputFormula k p} {row} (h : row ∈ types root) :
    IsType root (· ∈ row) := by
  obtain ⟨sub, rules⟩ := List.mem_filter.mp h
  exact ⟨subset_of_mem_subsets sub, fun x hx => of_decide_eq_true (List.all_eq_true.mp rules x hx)⟩

/-- Exact coverage, up to membership, of all predicates satisfying T1–T4. -/
theorem isType_iff_enumerated (root : InputFormula k p) (S : InputFormula k p → Prop) :
    IsType root S ↔ ∃ row ∈ types root, ∀ x, x ∈ row ↔ S x := by
  classical
  constructor
  · intro h
    let row := (closure root).filter fun x => decide (S x)
    have mem (x) : x ∈ row ↔ S x := by
      simp only [row, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun sx => ⟨h.subset x sx,sx⟩⟩
    have eq : (· ∈ row) = S := funext fun x => propext (mem x)
    refine ⟨row, List.mem_filter.mpr ⟨filter_mem_subsets _ _, List.all_eq_true.mpr ?_⟩, mem⟩
    intro x hx
    apply decide_eq_true
    rw [eq]
    exact h.rules x hx
  · rintro ⟨row,hr,mem⟩
    have eq : (· ∈ row) = S := funext fun x => propext (mem x)
    exact eq ▸ isType_of_mem hr

theorem types_length_le (root : InputFormula k p) :
    (types root).length ≤ 2 ^ (4 * root.decode.nodeCount) := by
  apply Nat.le_trans (List.length_filter_le ..)
  rw [subsets_length]
  exact Nat.pow_le_pow_right (by decide) (closure_size root).2

private theorem truth_rule {State : Type} (M : Model (Fin k) State (Fin p)) (s : State)
    (x : InputFormula k p) : localRule (fun y => M.Satisfies y.decode s) x := by
  classical
  cases x with
  | atom | next => trivial
  | disj => rfl
  | neg => exact Classical.not_not.symm
  | always c a =>
    simp only [localRule, decode, M.satisfies_next_iff_cpre]
    exact M.safe_unfold (members c) (M.Satisfies a.decode) s
  | «until» c a b =>
    simp only [localRule, decode, M.satisfies_next_iff_cpre]
    exact M.reachUntil_unfold (members c) (M.Satisfies a.decode) (M.Satisfies b.decode) s

/-- The state type records exactly the true members of the input closure. -/
def stateType {State : Type} (M : Model (Fin k) State (Fin p)) (s : State)
    (root x : InputFormula k p) : Prop := x ∈ closure root ∧ M.Satisfies x.decode s

theorem stateType_isType {State : Type} (M : Model (Fin k) State (Fin p)) (s : State)
    (root : InputFormula k p) : IsType root (stateType M s root) := by
  refine ⟨fun _ h => h.1, ?_⟩
  intro x hx
  have atRoot : stateType M s root x ↔ M.Satisfies x.decode s := by simp [stateType, hx]
  have atChild (y) (hy : y ∈ obligations x) : stateType M s root y ↔ M.Satisfies y.decode s := by
    simp [stateType, closure_closed root x hx y hy]
  have truth := truth_rule M s x
  cases x with
  | atom | next => trivial
  | neg a =>
    simpa only [localRule, atRoot, atChild a (by simp [obligations])] using truth
  | disj a b =>
    simpa only [localRule, atRoot, atChild a (by simp [obligations]),
      atChild b (by simp [obligations])] using truth
  | always c a =>
    simpa only [localRule, atRoot, atChild a (by simp [obligations]),
      atChild (.next c (.always c a)) (by simp [obligations])] using truth
  | «until» c a b =>
    simpa only [localRule, atRoot, atChild a (by simp [obligations]),
      atChild b (by simp [obligations]), atChild (.next c (.until c a b)) (by simp [obligations])] using truth

/-- At time zero an until target may hold while its guard fails. -/
example :
    let a : InputFormula 1 2 := .atom 0
    let b : InputFormula 1 2 := .atom 1
    let u := InputFormula.until #v[true] a b
    localRule (· ∈ [b,u]) u ∧ ¬ localRule (· ∈ [b]) u := by decide

end ATL.TypeElimination
