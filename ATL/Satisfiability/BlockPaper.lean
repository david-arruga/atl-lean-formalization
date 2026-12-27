import ATL.Satisfiability.BlockNames

/-! RS19, page 14. Primitive falsity and implication, with the
ordinary inclusive guard and goal semantics for strong until.
A spare proposition interprets no source atom. It may have any
valuation because its only new use is in a contradiction. -/
namespace ATL.Block.Paper
variable {A B S : Type} {k : Nat}

inductive Expr (A B : Type) where
  | atom (a : B)
  | bot
  | imp (f g : Expr A B)
  | next (C : A → Prop) (f : Expr A B)
  | always (C : A → Prop) (f : Expr A B)
  | until (C : A → Prop) (f g : Expr A B)

def nodes : Expr A B → Nat
  | .atom _ | .bot => 1
  | .imp f g | .until _ f g => nodes f + nodes g + 1
  | .next _ f | .always _ f => nodes f + 1

def holds (G : Game A S) (V : S → B → Prop) : Expr A B → S → Prop
  | .atom a => fun s => V s a
  | .bot => fun _ => False
  | .imp f g => fun s => holds G V f s → holds G V g s
  | .next C f => G.cpre C (holds G V f)
  | .always C f => G.safe C (holds G V f)
  | .until C f g => G.reachUntil C (holds G V f) (holds G V g)

def lower : Expr A B → Formula A (Option B)
  | .atom a => .atom (some a)
  | .bot => .falsity none
  | .imp f g => .imp (lower f) (lower g)
  | .next C f => .next C (lower f)
  | .always C f => .always C (lower f)
  | .until C f g => .until C (lower f) (lower g)

def raise : Formula A B → Expr A B
  | .atom a => .atom a
  | .neg f => .imp (raise f) .bot
  | .disj f g => .imp (.imp (raise f) .bot) (raise g)
  | .next C f => .next C (raise f)
  | .always C f => .always C (raise f)
  | .until C f g => .until C (raise f) (raise g)

theorem lower_size (f : Expr A B) : (lower f).nodeCount ≤ 5*nodes f := by
  induction f <;>
    simp only [nodes,lower,Formula.imp,Formula.falsity,Formula.truth,Formula.nodeCount,
      Nat.mul_add] <;> omega

theorem raise_size (f : Formula A B) : nodes (raise f) ≤ 3*f.nodeCount := by
  induction f <;>
    simp only [nodes,raise,Formula.nodeCount,Nat.mul_add] <;> omega

theorem lower_truth (M : Model A S (Option B)) (V : S → B → Prop)
    (e : ∀ s a, M.label s (some a) = V s a) (f : Expr A B) :
    M.Satisfies (lower f) = holds M.toGame V f := by
  induction f with
  | atom a => exact funext fun s => e s a
  | bot => exact funext fun s => propext (iff_false_intro (M.not_satisfies_falsity none s))
  | imp f g ih jh =>
    funext s
    rw [lower,M.satisfies_imp,ih,jh,holds]
  | next C f ih =>
    funext s
    rw [lower,M.satisfies_next_iff_cpre,ih,holds]
  | always C f ih =>
    change M.safe C (M.Satisfies (lower f)) = _
    rw [ih,holds]
  | «until» C f g ih jh =>
    change M.reachUntil C (M.Satisfies (lower f)) (M.Satisfies (lower g)) = _
    rw [ih,jh,holds]

theorem raise_truth (M : Model A S B) (f : Formula A B) :
    holds M.toGame M.label (raise f) = M.Satisfies f := by
  induction f with
  | atom a => rfl
  | neg f ih =>
    rw [raise,holds,ih]
    rfl
  | disj f g ih jh =>
    funext s
    simp only [raise,holds,ih,jh,Model.Satisfies]
    by_cases h : M.Satisfies f s <;> simp [h]
  | next C f ih =>
    funext s
    rw [raise,holds,ih,M.satisfies_next_iff_cpre]
  | always C f ih => rw [raise,holds,ih]; rfl
  | «until» C f g ih jh => rw [raise,holds,ih,jh]; rfl

end ATL.Block.Paper
