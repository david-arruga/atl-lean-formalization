import ATL.Completeness.FiniteModel
import ATL.Model.ActionCopies

/-! The bounded-branching model theorem (Goranko and van Drimmelen,
Corollary 45). For a fixed number of agents the full tree depends only on
formula length. Its valuation may depend on the formula. -/
namespace ATL
open NormalForm NormalForm.ExtendedClosure

private theorem length_dual {Agent Atom : Type} (x : NormalForm Agent Atom) :
    x.dual.subformulas.length = x.subformulas.length := by
  induction x <;> simp_all [NormalForm.dual, subformulas]

theorem Formula.normalized_length_le {Agent Atom : Type} (f : Formula Agent Atom) :
    f.normalize.subformulas.length ≤ f.nodeCount := by
  induction f <;> simp_all [Formula.nodeCount, Formula.normalize, subformulas, length_dual] <;> omega

namespace FinalTree

/-- Uniform number of actions for a fixed player signature and formula length. -/
def uniformMoves (n length : Nat) := (4 * length) * (1 + 2 ^ n * 2) + 1

theorem uniformMoves_pos (n length : Nat) : 0 < uniformMoves n length := Nat.zero_lt_succ _

theorem moveBound_le_uniform {n : Nat} {Atom : Type} (f : Formula (Fin n) Atom) :
    moveBound f.normalize ≤ uniformMoves n f.nodeCount := by
  let x := f.normalize
  have closureBound := Nat.le_trans (closure_length_le x) (Nat.mul_le_mul_left 4 f.normalized_length_le)
  exact Nat.le_trans (moveBound_le_generators x) (Nat.succ_le_succ (Nat.le_trans
    (generators_length_le x) (Nat.mul_le_mul_right _ closureBound)))

/-- Full tree with one child per joint profile, numbered in base k.
The newest child index is stored at the front of the address. -/
def regularTree {n k : Nat} {Atom : Type} (positive : 0 < k)
    (V : List (Fin (k ^ n)) → Atom → Prop) : Model (Fin n) (List (Fin (k ^ n))) Atom :=
  Model.ofTransition (Act := Fin k) ⟨⟨0, positive⟩⟩ (fun a j => MoveTable.childIndex j :: a) V

/-- The immediate successors are exactly the k^n distinct indexed children. -/
theorem regularTree_successor_iff {n k : Nat} {Atom : Type} (positive : 0 < k)
    (V : List (Fin (k ^ n)) → Atom → Prop) (a b : List (Fin (k ^ n))) :
    (∃ j, (regularTree positive V).next a j = b) ↔ ∃ i, b = i :: a := by
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨MoveTable.profileOfIndex positive i, congrArg (· :: a) (MoveTable.index_profile positive i)⟩

/-- Any larger common move menu realizes the canonical tree's ATL theory
at its root on the full tree of the new degree. -/
theorem regularTree_of_root {n k : Nat} {Atom : Type} {p : Atom} {x : NormalForm (Fin n) Atom}
    (g : Gamma p x) (room : moveBound x ≤ k) :
    ∃ V, ∀ f : Formula (Fin n) Atom, (model g).Satisfies f [] ↔
      (regularTree (Nat.lt_of_lt_of_le (hk x) room) V).Satisfies f [] := by
  let positive := Nat.lt_of_lt_of_le (hk x) room
  let project (b : Fin k) : Fin (moveBound x) := if h : b.val < moveBound x then ⟨b.val, h⟩ else ⟨0, hk x⟩
  let embed (a : Fin (moveBound x)) := Fin.castLE room a
  have sectionLaw (a : Fin (moveBound x)) : project (embed a) = a := by simp [project, embed, a.isLt]
  let dropCopies (a : List (Fin (k ^ n))) : Address x :=
    a.map fun i => project ∘ MoveTable.profileOfIndex positive i
  let U (a : Address x) (z : Atom) := (model g).label a z
  let V (b : List (Fin (k ^ n))) := U (dropCopies b)
  refine ⟨V, fun f => ?_⟩
  have copies := Model.satisfies_action_copies ⟨⟨0, hk x⟩⟩ ⟨⟨0, positive⟩⟩
    project embed sectionLaw (fun (a : Address x) j => j :: a) U f
  apply (Iff.of_eq (congrFun copies [])).trans
  apply Model.satisfies_of_transition_relation (Act := Fin k) ⟨⟨0, positive⟩⟩
    (σ := fun a j => (project ∘ j) :: a) (δ := fun b j => MoveTable.childIndex j :: b)
    (U := U) (V := V) (s := []) (t := [])
    (fun a b => a = dropCopies b) _ _ f rfl
  · rintro _ b rfl j
    simp [dropCopies, MoveTable.profile_index]
  · rintro _ b rfl z; rfl

-- Every formula in the AHK grammar contains an atom for the Hilbert basis.
private def baseAtom {Agent Atom : Type} : Formula Agent Atom → Atom
  | .atom p => p
  | .neg f | .next _ f | .always _ f | .disj f _ | .until _ f _ => baseAtom f

/-- Corollary 45. Only the valuation is existential: at fixed n and length
the branching degree, joint moves and transition tree are the same. -/
theorem bounded_branching_model {n : Nat} {Atom State : Type}
    (M : Model (Fin n) State Atom) {f : Formula (Fin n) Atom} {s : State} (h : M.Satisfies f s) :
    ∃ V : List (Fin ((uniformMoves n f.nodeCount) ^ n)) → Atom → Prop,
      (regularTree (uniformMoves_pos n f.nodeCount) V).Satisfies f [] := by
  let p := baseAtom f
  obtain ⟨g, root⟩ := tree_model_exists p f (M.consistent_of_satisfies h p)
  obtain ⟨V, agrees⟩ := regularTree_of_root g (moveBound_le_uniform f)
  exact ⟨V, (agrees f).mp root⟩

end FinalTree
end ATL
