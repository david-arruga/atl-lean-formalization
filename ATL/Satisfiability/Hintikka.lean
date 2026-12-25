import ATL.Game.CoStrategyDuality

/-! GS09, Definitions 2.1, 3.1, 3.2 and 3.4. Keep implication primitive
here so that a label need not contain any logically equivalent rewriting.
Conjunction abbreviates the negation of implication into a negation.
All strategic semantics come from the classical ATL model. -/
namespace ATL.Hintikka

inductive Form (A P : Type) where
  | atom (a : P)
  | neg (f : Form A P)
  | imp (f g : Form A P)
  | next (C : A → Prop) (f : Form A P)
  | always (C : A → Prop) (f : Form A P)
  | until (C : A → Prop) (f g : Form A P)

variable {A P S : Type}

def conj (f g : Form A P) : Form A P := .neg (.imp f (.neg g))

def core : Form A P → Formula A P
  | .atom a => .atom a
  | .neg f => .neg (core f)
  | .imp f g => .imp (core f) (core g)
  | .next C f => .next C (core f)
  | .always C f => .always C (core f)
  | .until C f g => .until C (core f) (core g)

def source : Formula A P → Form A P
  | .atom a => .atom a
  | .neg f => .neg (source f)
  | .disj f g => .imp (.neg (source f)) (source g)
  | .next C f => .next C (source f)
  | .always C f => .always C (source f)
  | .until C f g => .until C (source f) (source g)

theorem roundtrip (M : Model A S P) (f : Formula A P) :
    M.Satisfies (core (source f)) = M.Satisfies f := by
  induction f <;> funext s <;>
    simp only [source,core,Formula.imp,Model.Satisfies,Classical.not_not, *]

abbrev Labels (A S P : Type) := S → Form A P → Prop

/-- All four alpha rows and all four beta rows on pp. 12–13.
The alternatives for a negated until both exclude its target now. -/
structure Closed (D : Form A P → Prop) : Prop where
  double : ∀ f, D (.neg (.neg f)) → D f
  refute : ∀ f g, D (.neg (.imp f g)) → D f ∧ D (.neg g)
  grand : ∀ f, D (.neg (.next (fun _ => True) f)) → D (.next (fun _ => False) (.neg f))
  persist : ∀ C f, D (.always C f) → D f ∧ D (.next C (.always C f))
  imply : ∀ f g, D (.imp f g) → D (.neg f) ∨ D g
  progress : ∀ C f g, D (.until C f g) → D g ∨ D (conj f (.next C (.until C f g)))
  block : ∀ C f g, D (.neg (.until C f g)) →
    D (conj (.neg g) (.neg f)) ∨ D (conj (.neg g) (.neg (.next C (.until C f g))))
  fail : ∀ C f, D (.neg (.always C f)) → D (.neg f) ∨ D (.neg (.next C (.always C f)))

/-- Partial labels. Neither completeness nor an a priori finite vocabulary
is imposed. The two eventuality deadlines may depend on the outcome. -/
structure Structure (G : Game A S) (L : Labels A S P) : Prop where
  consistent : ∀ s f, L s (.neg f) → ¬ L s f
  closed : ∀ s, Closed (L s)
  next : ∀ s C f, L s (.next C f) → G.cpre C (fun t => L t f) s
  counter : ∀ s C f, L s (.neg (.next C f)) →
    ∃ c : G.CompletionMove C s, ∀ m, L (G.next s (c m).val) (.neg f)
  fulfil : ∀ s C f g, L s (.until C f g) →
    ∃ F : G.Strategy C, ∀ u, G.Outcome C s F u →
      ∃ i, L (u i) g ∧ ∀ j < i, L (u j) f
  failure : ∀ s C f, L s (.neg (.always C f)) →
    ∃ R : G.CompletionStrategy C, ∀ u, G.CompletionOutcome C s R u →
      ∃ i, L (u i) (.neg f)

def extended (M : Model A S P) : Labels A S P := fun s f => M.Satisfies (core f) s

def expand (G : Game A S) (L : Labels A S P) : Model A S P :=
  ⟨G,fun s a => L s (.atom a)⟩

def Witness (G : Game A S) (L : Labels A S P) (f : Form A P) :=
  Structure G L ∧ ∃ s, L s f

theorem Closed.unpack {D : Form A P → Prop} (h : Closed D) {f g : Form A P}
    (a : D (conj f g)) : D f ∧ D g := by
  have b := h.refute _ _ a
  exact ⟨b.1,h.double _ b.2⟩

end ATL.Hintikka
