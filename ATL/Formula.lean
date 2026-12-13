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

namespace Formula

variable {Agent Atom : Type}

def imp (φ ψ : Formula Agent Atom) := disj (neg φ) ψ
def equiv (φ ψ : Formula Agent Atom) := conj (imp φ ψ) (imp ψ φ)
def truth (p : Atom) : Formula Agent Atom := disj (atom p) (neg (atom p))
def falsity (p : Atom) : Formula Agent Atom := neg (truth p)
/-- Eventuality as strong until with a tautological guard (Definition 4). -/
def eventually (p : Atom) (A : Agent → Prop) (φ : Formula Agent Atom) := Formula.until A (truth p) φ

def everywhere (φ : Formula Agent Atom) := always (fun _ => False) φ

/-- The leftmost atom, available because the original grammar has no nullary
Boolean constants. It can supply the base atom for the Hilbert calculus. -/
def baseAtom : Formula Agent Atom → Atom
  | .atom p => p
  | .neg f | .next _ f | .always _ f | .disj f _ | .until _ f _ => baseAtom f

end Formula
end ATL
