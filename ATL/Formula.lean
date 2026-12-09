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

/-- Conjunction as a derived Boolean connective of the AHK grammar. -/
def Formula.conj {Agent Atom : Type} (φ ψ : Formula Agent Atom) : Formula Agent Atom :=
  .neg (.disj (.neg φ) (.neg ψ))

end ATL
