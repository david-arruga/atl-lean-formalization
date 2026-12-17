import ATL.Complexity.HardAddress
import ATL.Satisfiability.CTLReduction

/-! Boolean and modal building blocks for finite serial CTL.
Existential next is expanded using negation and universal next. -/
namespace ATL.Complexity.HardLogic

abbrev F (p : Nat) := CTL.Formula (Fin p)
structure Graph (S : Type) (p : Nat) where
  edge : S → S → Prop
  label : S → Fin p → Prop
  serial : ∀ s, ∃ t, edge s t

variable {S : Type} {p : Nat}
def sat (G : Graph S p) (s : S) (f : F p) := f.Satisfies G.edge G.label s
def both (f g : F p) : F p := .neg (.disj (.neg f) (.neg g))
def imp (f g : F p) : F p := .disj (.neg f) g
def top (a : Fin p) : F p := .disj (.atom a) (.neg (.atom a))
def ax (f : F p) : F p := .next .all f
def ex (f : F p) : F p := .neg (ax (.neg f))
def ag (f : F p) : F p := .always .all f

variable {α : Type}
def every (a : Fin p) (xs : List α) (f : α → F p) :=
  xs.foldr (fun x z => both (f x) z) (top a)
def anyOf (a : Fin p) (xs : List α) (f : α → F p) :=
  CTL.Formula.neg (every a xs (fun x => .neg (f x)))

variable (G : Graph S p) (s : S)

@[simp] theorem atom (a : Fin p) : sat G s (.atom a) ↔ G.label s a := Iff.rfl
@[simp] theorem neg (f : F p) : sat G s (.neg f) ↔ ¬ sat G s f := Iff.rfl
@[simp] theorem conj (f g : F p) : sat G s (both f g) ↔ sat G s f ∧ sat G s g := by
  change ¬ (¬ sat G s f ∨ ¬ sat G s g) ↔ _
  exact by grind
@[simp] theorem implies (f g : F p) : sat G s (imp f g) ↔ (sat G s f → sat G s g) := by
  change (¬ sat G s f ∨ sat G s g) ↔ _
  exact by grind
@[simp] theorem truth (a : Fin p) : sat G s (top a) := Classical.em _

@[simp] theorem all_iff (a : Fin p) (xs : List α) (f : α → F p) :
    sat G s (every a xs f) ↔ ∀ x ∈ xs, sat G s (f x) := by
  induction xs with
  | nil => simp [every]
  | cons x xs ih =>
    change sat G s (both (f x) (every a xs f)) ↔ _
    simp [ih]

@[simp] theorem any_iff (a : Fin p) (xs : List α) (f : α → F p) :
    sat G s (anyOf a xs f) ↔ ∃ x ∈ xs, sat G s (f x) := by
  simp [anyOf]

theorem path {t : S} (h : G.edge s t) :
    ∃ π, CTL.PathFrom G.edge s π ∧ π 1 = t := by
  let tail : Nat → S := Nat.rec t (fun _ x => Classical.choose (G.serial x))
  let π : Nat → S := fun i : Nat => Nat.casesOn i s tail
  refine ⟨π,⟨rfl,?_⟩,rfl⟩
  intro i
  cases i with
  | zero => exact h
  | succ i => exact Classical.choose_spec (G.serial (tail i))

@[simp] theorem ax_iff (f : F p) :
    sat G s (ax f) ↔ ∀ t, G.edge s t → sat G t f := by
  constructor
  · intro h t ht
    obtain ⟨π,hπ,rfl⟩ := path G s ht
    exact h π hπ
  · intro h π hπ
    exact h _ (hπ.1 ▸ hπ.2 0)

@[simp] theorem ex_iff (f : F p) :
    sat G s (ex f) ↔ ∃ t, G.edge s t ∧ sat G t f := by
  simp [ex]

end ATL.Complexity.HardLogic
