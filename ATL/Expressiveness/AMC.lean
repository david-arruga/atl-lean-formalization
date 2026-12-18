import ATL.Game.Coalition

/-! Alternating μ-calculus in positive normal form (AHK02 §6.1).
Indices count enclosing binders, starting at zero. Only atomic labels
can occur negatively. A box denotes the dual of the strategic next step. -/
namespace ATL

inductive AMC (Agent Atom : Type) where
  | atom (p : Atom)
  | negAtom (p : Atom)
  | var (i : Nat)
  | conj (f g : AMC Agent Atom)
  | disj (f g : AMC Agent Atom)
  | dia (A : Agent → Prop) (f : AMC Agent Atom)
  | box (A : Agent → Prop) (f : AMC Agent Atom)
  | mu (f : AMC Agent Atom)
  | nu (f : AMC Agent Atom)

namespace AMC
variable {Agent Atom S : Type}

def dual : AMC Agent Atom → AMC Agent Atom
  | .atom p => .negAtom p
  | .negAtom p => .atom p
  | .var i => .var i
  | .conj f g => .disj f.dual g.dual
  | .disj f g => .conj f.dual g.dual
  | .dia A f => .box A f.dual
  | .box A f => .dia A f.dual
  | .mu f => .nu f.dual
  | .nu f => .mu f.dual

theorem dual_dual (f : AMC Agent Atom) : f.dual.dual = f := by
  induction f <;> simp_all [dual]

/-- At depth n the first n indices refer to local binders. -/
def Scoped (n : Nat) : AMC Agent Atom → Prop
  | .atom _ | .negAtom _ => True
  | .var i => i < n
  | .conj f g | .disj f g => f.Scoped n ∧ g.Scoped n
  | .dia _ f | .box _ f => f.Scoped n
  | .mu f | .nu f => f.Scoped (n+1)

inductive Kind where
  | least
  | greatest
  deriving DecidableEq

def Kind.flip : Kind → Kind
  | .least => .greatest
  | .greatest => .least

/-- An index remains available only while every intervening binder
has the kind that introduced it. Once lost, it cannot be restored. -/
def enter (k : Kind) (Γ : Nat → Kind → Prop) : Nat → Kind → Prop
  | 0, l => l = k
  | i+1, l => l = k ∧ Γ i l

def Admissible (Γ : Nat → Kind → Prop) : AMC Agent Atom → Prop
  | .atom _ | .negAtom _ => True
  | .var i => ∃ k, Γ i k
  | .conj f g | .disj f g => f.Admissible Γ ∧ g.Admissible Γ
  | .dia _ f | .box _ f => f.Admissible Γ
  | .mu f => f.Admissible (enter .least Γ)
  | .nu f => f.Admissible (enter .greatest Γ)

def AFSentence (f : AMC Agent Atom) := f.Admissible (fun _ _ => False)

theorem Admissible.scoped {f : AMC Agent Atom} {Γ : Nat → Kind → Prop}
    (h : f.Admissible Γ) {n : Nat} (bound : ∀ i k, Γ i k → i < n) : f.Scoped n := by
  induction f generalizing n Γ with
  | atom | negAtom => trivial
  | var i =>
    obtain ⟨k, hk⟩ := h
    exact bound i k hk
  | conj _ _ ih jh | disj _ _ ih jh => exact ⟨ih h.1 bound, jh h.2 bound⟩
  | dia _ _ ih | box _ _ ih => exact ih h bound
  | mu _ ih | nu _ ih =>
    rw [Scoped]
    rw [Admissible] at h
    apply ih h
    intro i k hi
    cases i with
    | zero => exact Nat.zero_lt_succ _
    | succ i => exact Nat.succ_lt_succ (bound i k hi.2)

theorem AFSentence.closed {f : AMC Agent Atom} (h : f.AFSentence) : f.Scoped 0 :=
  Admissible.scoped h (fun _ _ bad => bad.elim)

private theorem enter_flip {Γ Δ : Nat → Kind → Prop}
    (sub : ∀ i k, Γ i k → Δ i k.flip) (k : Kind) :
    ∀ i l, enter k Γ i l → enter k.flip Δ i l.flip := by
  intro i l h
  cases i with
  | zero => exact congrArg Kind.flip h
  | succ i => exact ⟨congrArg Kind.flip h.1, sub i l h.2⟩

theorem Admissible.dual {f : AMC Agent Atom} {Γ Δ : Nat → Kind → Prop}
    (h : f.Admissible Γ) (sub : ∀ i k, Γ i k → Δ i k.flip) : f.dual.Admissible Δ := by
  induction f generalizing Γ Δ with
  | atom | negAtom => trivial
  | var i =>
    obtain ⟨k, hk⟩ := h
    exact ⟨k.flip, sub i k hk⟩
  | conj _ _ ih jh | disj _ _ ih jh => exact ⟨ih h.1 sub, jh h.2 sub⟩
  | dia _ _ ih | box _ _ ih => exact ih h sub
  | mu _ ih => exact ih h (enter_flip sub .least)
  | nu _ ih => exact ih h (enter_flip sub .greatest)

theorem AFSentence.dual {f : AMC Agent Atom} (h : f.AFSentence) : f.dual.AFSentence :=
  Admissible.dual h (fun _ _ bad => bad.elim)

end AMC
end ATL
