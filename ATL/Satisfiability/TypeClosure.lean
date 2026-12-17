import ATL.Util.List
import ATL.Satisfiability.Input

/-! Extended closure for type elimination (Walther et al., Definition 4.1).
The input retains its original Boolean syntax, including repeated negations. -/
namespace ATL.TypeElimination
open InputFormula
variable {k p : Nat}

/-- Immediate subformulas, single negation, and the temporal continuation.
For a negation its operand serves as both subformula and single negation. -/
def obligations : InputFormula k p → List (InputFormula k p)
  | f@(.atom _) => [.neg f]
  | .neg a => [a]
  | f@(.disj a b) => [a, b, .neg f]
  | f@(.next _ a) => [a, .neg f]
  | f@(.always c a) => [a, .neg f, .next c f]
  | f@(.until c a b) => [a, b, .neg f, .next c f]

private def entries : InputFormula k p → List (InputFormula k p)
  | f@(.atom _) => [f, .neg f]
  | f@(.neg a) => f :: entries a
  | f@(.disj a b) => f :: .neg f :: (entries a ++ entries b)
  | f@(.next _ a) => f :: .neg f :: entries a
  | f@(.always c a) => f :: .neg f :: .next c f :: .neg (.next c f) :: entries a
  | f@(.until c a b) => f :: .neg f :: .next c f :: .neg (.next c f) :: (entries a ++ entries b)

/-- A duplicate-free list for use as the domain of truth assignments. -/
def closure (f : InputFormula k p) := (entries f).eraseDups

def Closed (S : InputFormula k p → Prop) : Prop :=
  ∀ x, S x → ∀ y ∈ obligations x, S y

private theorem root_mem (f : InputFormula k p) : f ∈ entries f := by
  cases f <;> simp [entries]

private theorem entries_closed (f : InputFormula k p) : Closed (· ∈ entries f) := by
  induction f with
  | atom a | neg a | disj a b | next c a | always c a | «until» c a b =>
    unfold Closed at *
    intro x hx y hy
    simp only [entries, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    repeat' first | rcases hx with rfl | hx
    all_goals first
      | simp only [obligations, List.mem_cons, List.not_mem_nil, or_false] at hy
        grind [root_mem]
      | grind [root_mem]

private theorem entries_least (S : InputFormula k p → Prop) (closed : Closed S)
    (f : InputFormula k p) (root : S f) : ∀ x ∈ entries f, S x := by
  induction f with
  | atom a | neg a | disj a b | next c a | always c a | «until» c a b =>
    have children := closed _ root
    simp only [obligations, List.mem_cons, List.not_mem_nil, or_false] at children
    intro x hx
    simp only [entries, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    have negNext (c : Vector Bool k) (t : InputFormula k p) (h : S (.next c t)) :
        S (.neg (.next c t)) := closed _ h _ (by simp [obligations])
    grind

theorem mem_closure_iff (f x : InputFormula k p) :
    x ∈ closure f ↔ ∀ S : InputFormula k p → Prop, S f → Closed S → S x := by
  simp only [closure, List.mem_eraseDups]
  exact ⟨fun hx S root closed => entries_least S closed f root x hx,
    fun h => h _ (root_mem f) (entries_closed f)⟩

theorem root_mem_closure (f : InputFormula k p) : f ∈ closure f :=
  List.mem_eraseDups.mpr (root_mem f)

theorem closure_closed (f : InputFormula k p) : Closed (· ∈ closure f) := by
  intro x hx y hy
  exact List.mem_eraseDups.mpr (entries_closed f x (List.mem_eraseDups.mp hx) y hy)

private theorem entries_length (f : InputFormula k p) :
    (entries f).length ≤ 4 * f.decode.nodeCount := by
  induction f <;> simp_all [entries, InputFormula.decode, Formula.nodeCount, Nat.mul_add] <;> omega

theorem closure_size (f : InputFormula k p) :
    (closure f).Nodup ∧ (closure f).length ≤ 4 * f.decode.nodeCount := by
  obtain ⟨nd, len⟩ := eraseDups_spec (entries f)
  exact ⟨nd, Nat.le_trans len (entries_length f)⟩

/-- Repeated negations remain distinct subformulas. A G continuation uses the original coalition. -/
example :
    let a : InputFormula 1 1 := .atom 0
    let g := InputFormula.always #v[true] a
    (closure (.neg (.neg a))).length = 3 ∧ (closure g).length = 6 ∧
      .next #v[true] g ∈ closure g ∧ .next #v[false] g ∉ closure g := by decide

/-- Occurrences in prefix order, retaining every repeated subtree. -/
def preorder : InputFormula k p → List (InputFormula k p)
  | f@(.atom _) => [f]
  | f@(.neg a) | f@(.next _ a) | f@(.always _ a) => f :: preorder a
  | f@(.disj a b) | f@(.until _ a b) => f :: (preorder a ++ preorder b)

/-- Extra closure entries contributed at one occurrence, including the
occurrence itself. The child of a negation has its own position. -/
def expansion : InputFormula k p → List (InputFormula k p)
  | f@(.neg _) => [f]
  | f@(.always c _) | f@(.until c _ _) => [f, .neg f, .next c f, .neg (.next c f)]
  | f => [f, .neg f]

theorem closure_preorder (f : InputFormula k p) :
    closure f = ((preorder f).flatMap expansion).eraseDups := by
  suffices entries f = (preorder f).flatMap expansion by rw [closure,this]
  induction f <;> simp [preorder, expansion, entries, *]

end ATL.TypeElimination
