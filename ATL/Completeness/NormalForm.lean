import ATL.Deduction.Derived

/-!
Goranko and van Drimmelen, Definitions 9–10 and Proposition 30. A sign
`true` means an outer negation, attached to an atom or a strategic modality.
-/
namespace ATL

inductive NormalForm (Agent Atom : Type) where
  | atom (negated : Bool) (p : Atom)
  | disj (φ ψ : NormalForm Agent Atom)
  | conj (φ ψ : NormalForm Agent Atom)
  | next (negated : Bool) (A : Agent → Prop) (φ : NormalForm Agent Atom)
  | always (negated : Bool) (A : Agent → Prop) (φ : NormalForm Agent Atom)
  | until (negated : Bool) (A : Agent → Prop) (φ ψ : NormalForm Agent Atom)

namespace NormalForm

variable {Agent Atom : Type}

/-- Normalized negation. At a strategic head only the outer sign changes. -/
def dual : NormalForm Agent Atom → NormalForm Agent Atom
  | .atom b p => .atom (!b) p
  | .disj φ ψ => .conj φ.dual ψ.dual
  | .conj φ ψ => .disj φ.dual ψ.dual
  | .next b A φ => .next (!b) A φ
  | .always b A φ => .always (!b) A φ
  | .until b A φ ψ => .until (!b) A φ ψ

@[simp] theorem dual_dual (φ : NormalForm Agent Atom) : φ.dual.dual = φ := by
  induction φ <;> simp_all [dual]

private def signed (b : Bool) (φ : Formula Agent Atom) := if b then φ.neg else φ

/-- Interpret the normal grammar in the original six-constructor syntax. -/
def toFormula : NormalForm Agent Atom → Formula Agent Atom
  | .atom b p => signed b (.atom p)
  | .disj φ ψ => .disj φ.toFormula ψ.toFormula
  | .conj φ ψ => .conj φ.toFormula ψ.toFormula
  | .next b A φ => signed b (.next A φ.toFormula)
  | .always b A φ => signed b (.always A φ.toFormula)
  | .until b A φ ψ => signed b (.until A φ.toFormula ψ.toFormula)

theorem propEval_dual (v : Formula Agent Atom → Prop) (φ : NormalForm Agent Atom) :
    Formula.propEval v φ.dual.toFormula ↔ ¬ Formula.propEval v φ.toFormula := by
  classical
  induction φ with
  | disj | conj => simp_all [dual, toFormula, Formula.conj, Formula.propEval] <;> grind
  | atom b | next b | always b | «until» b =>
    cases b <;> simp [dual, toFormula, signed, Formula.propEval]

end NormalForm

namespace Formula

variable {Agent Atom : Type}

def normalize : Formula Agent Atom → NormalForm Agent Atom
  | .atom p => .atom false p
  | .neg φ => φ.normalize.dual
  | .disj φ ψ => .disj φ.normalize ψ.normalize
  | .next A φ => .next false A φ.normalize
  | .always A φ => .always false A φ.normalize
  | .until A φ ψ => .until false A φ.normalize ψ.normalize

/-- Normalizing an encoded normal formula returns it literally. -/
@[simp] theorem normalize_toFormula (φ : NormalForm Agent Atom) : φ.toFormula.normalize = φ := by
  induction φ with
  | disj | conj => simp_all [NormalForm.toFormula, conj, normalize, NormalForm.dual]
  | atom b | next b | always b | «until» b =>
    cases b <;> simp_all [NormalForm.toFormula, NormalForm.signed, normalize, NormalForm.dual]

end Formula

namespace Derivable
open Formula
variable {Agent Atom : Type} (p : Atom)

local macro "bool_step" : tactic => `(tactic|
  (intros; simp only [equiv, conj, imp, propEval] at *; grind))

private theorem forward {φ ψ : Formula Agent Atom} (h : Derivable p (equiv φ ψ)) :
    Derivable p (imp φ ψ) := of_prop_consequence p h (by bool_step)

private theorem backward {φ ψ : Formula Agent Atom} (h : Derivable p (equiv φ ψ)) :
    Derivable p (imp ψ φ) := of_prop_consequence p h (by bool_step)

private theorem both {φ ψ : Formula Agent Atom} (h : Derivable p (imp φ ψ))
    (k : Derivable p (imp ψ φ)) : Derivable p (equiv φ ψ) :=
  of_two_prop_consequences p h k (by bool_step)

/-- Proposition 30 is a derivation in the Hilbert calculus for every formula. -/
theorem normalize_equiv (φ : Formula Agent Atom) :
    Derivable p (equiv φ φ.normalize.toFormula) := by
  induction φ with
  | atom a => exact taut _ (by change ∀ v, propEval v (equiv (.atom a) (.atom a)); bool_step)
  | neg φ ih =>
    apply of_prop_consequence p ih
    intro v h
    simp only [normalize, equiv, conj, imp, propEval, NormalForm.propEval_dual] at *
    grind
  | disj φ ψ ihφ ihψ =>
    change Derivable p (equiv (.disj φ ψ) (.disj _ _))
    exact of_two_prop_consequences p ihφ ihψ (by bool_step)
  | next A φ ih => exact both p (nextMono A (forward p ih)) (nextMono A (backward p ih))
  | always A φ ih => exact both p (always_mono p A (forward p ih)) (always_mono p A (backward p ih))
  | «until» A φ ψ ihφ ihψ =>
    exact both p (until_mono p A (forward p ihφ) (forward p ihψ))
      (until_mono p A (backward p ihφ) (backward p ihψ))

end Derivable
end ATL
