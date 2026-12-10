/-!
State-formula grammar of Alur, Henzinger and Kupferman (2002), §3.1.
Each temporal constructor binds its own coalition. Specialise the parameters
to the finite sets of players and atomic propositions for the original syntax.
-/
namespace ATL

/-- State formulas of ATL with next, always and strong until. -/
inductive Formula (Agent Atom : Type) where
  | atom (p : Atom)
  | neg (φ : Formula Agent Atom)
  | disj (φ ψ : Formula Agent Atom)
  | next (C : Agent → Prop) (φ : Formula Agent Atom)
  | always (C : Agent → Prop) (φ : Formula Agent Atom)
  | until (C : Agent → Prop) (φ ψ : Formula Agent Atom)

/-- Formula length counted in nodes of the original ATL grammar.
An atom or a coalition annotation does not depend on a choice of encoding. -/
def Formula.nodeCount {Agent Atom : Type} : Formula Agent Atom → Nat
  | .atom _ => 1
  | .neg f | .next _ f | .always _ f => f.nodeCount + 1
  | .disj f g | .until _ f g => f.nodeCount + g.nodeCount + 1

/-- Conjunction as a derived Boolean connective of the AHK grammar. -/
def Formula.conj {Agent Atom : Type} (φ ψ : Formula Agent Atom) : Formula Agent Atom :=
  .neg (.disj (.neg φ) (.neg ψ))

end ATL
