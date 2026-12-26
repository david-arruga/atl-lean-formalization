import ATL.Complexity.ATSClauseLists
import ATL.Game.Until

/-! MC-011. Sequential three-literal satisfiability, following LMO08,
Proposition 3.10. Level r is zero-based. The first m names are local
to that level. All other references must be strictly earlier levels.
The reduction shares the local player indices across root states. -/
namespace ATL.Complexity.ATSSNSAT

abbrev Var (m p : Nat) := Sum (Fin m) (Fin p)
abbrev Player (m p : Nat) := Option (Var m p)
abbrev Pattern := Fin 3 → Bool

structure Instance (m n p : Nat) where
  clause : Fin p → Fin n → Fin 3 → Var m p × Bool
  earlier : ∀ r j i t, (clause r j i).1 = .inr t → t.val < r.val
  positive : 0 < n

@[instance_reducible] private def equalPattern (a b : Pattern) : Decidable (a = b) :=
  decidable_of_iff (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2) (by
    constructor
    · rintro ⟨e,f,g⟩
      funext i
      have u : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases u with rfl | rfl | rfl <;> assumption
    · rintro rfl
      exact ⟨rfl,rfl,rfl⟩)

attribute [local instance] equalPattern

inductive State (n p : Nat) where
  | root (r : Fin p)
  | negative (r : Fin p)
  | middle (r : Fin p)
  | pattern (r : Fin p) (j : Fin n) (b : Pattern)
  deriving DecidableEq

variable {m n p : Nat}

abbrev Challenge (n p : Nat) := Sum (Fin n) (Fin p)

def Action (n : Nat) : Player m p → Type
  | none => Challenge n p
  | some _ => Bool

def coalition : Player m p → Prop
  | none => False
  | some _ => True

def goal (f : Formula (Player m p) (Fin 2)) : Formula (Player m p) (Fin 2) :=
  .disj (.atom 1) (.next (fun _ => True) (.conj (.atom 0)
    (.next (fun _ => True) (.neg f))))

def psi (m p : Nat) : Nat → Formula (Player m p) (Fin 2)
  | 0 => .truth 0
  | t+1 => .until coalition (.neg (.atom 0)) (goal (psi m p t))

theorem node_count (m p t : Nat) : (psi m p t).nodeCount = 13*t+4 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [psi,goal,Formula.conj,Formula.nodeCount,ih]
    omega

end ATL.Complexity.ATSSNSAT
