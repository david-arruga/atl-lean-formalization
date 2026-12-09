import ATL.Formula

/-!
The Hilbert calculus of Goranko and van Drimmelen (TCS 353, 2006, §4.1,
Definition 27). Definition 4 fixes an atom to abbreviate truth and falsity.
The TAUT family here contains all classical propositional tautologies.
-/
namespace ATL.Formula

variable {Agent Atom : Type}

def imp (φ ψ : Formula Agent Atom) := disj (neg φ) ψ
def equiv (φ ψ : Formula Agent Atom) := conj (imp φ ψ) (imp ψ φ)
def truth (p : Atom) : Formula Agent Atom := disj (atom p) (neg (atom p))
def falsity (p : Atom) : Formula Agent Atom := neg (truth p)
/-- Eventuality as strong until with a tautological guard (Definition 4). -/
def eventually (p : Atom) (A : Agent → Prop) (φ : Formula Agent Atom) := Formula.until A (truth p) φ

def everywhere (φ : Formula Agent Atom) := always (fun _ => False) φ

/-- Propositional evaluation treats atoms and whole modal subformulas as
propositional variables. A repeated subformula receives the same value. -/
def propEval (value : Formula Agent Atom → Prop) : Formula Agent Atom → Prop
  | neg φ => ¬ propEval value φ
  | disj φ ψ => propEval value φ ∨ propEval value ψ
  | φ => value φ

end ATL.Formula

namespace ATL

open Formula

/-- Theorems derivable without premises. The fixed atom p belongs to the
signature and supplies the source's Boolean constants throughout a derivation. -/
inductive Derivable {Agent Atom : Type} (p : Atom) : Formula Agent Atom → Prop where
  | taut (φ) (h : ∀ value, propEval value φ) : Derivable p φ
  | bottom (A) : Derivable p (neg (next A (falsity p)))
  | top (A) : Derivable p (next A (truth p))
  | grand (φ) : Derivable p (imp (neg (next (fun _ => False) (neg φ))) (next (fun _ => True) φ))
  | superadd (A B : Agent → Prop) (φ ψ) (disjoint : ∀ a, A a → B a → False) :
      Derivable p (imp (conj (next A φ) (next B ψ)) (next (fun a => A a ∨ B a) (conj φ ψ)))
  | fpAlways (A) (φ) : Derivable p (equiv (always A φ) (conj φ (next A (always A φ))))
  | gfp (A) (φ θ) : Derivable p
      (imp (everywhere (imp θ (conj φ (next A θ)))) (everywhere (imp θ (always A φ))))
  | fpUntil (A) (φ ψ) :
      Derivable p (equiv (Formula.until A φ ψ) (disj ψ (conj φ (next A (Formula.until A φ ψ)))))
  | lfp (A) (φ ψ θ) : Derivable p
      (imp (everywhere (imp (disj ψ (conj φ (next A θ))) θ)) (everywhere (imp (Formula.until A φ ψ) θ)))
  | mp {φ ψ} : Derivable p φ → Derivable p (imp φ ψ) → Derivable p ψ
  | nextMono (A) {φ ψ} : Derivable p (imp φ ψ) → Derivable p (imp (next A φ) (next A ψ))
  | necessitate {φ} : Derivable p φ → Derivable p (everywhere φ)

end ATL
