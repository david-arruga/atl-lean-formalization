import ATL.Complexity.HardReduction

/-! Fragment certificate after expansion of all Boolean and modal macros. -/
namespace ATL.Complexity.HardFragment
open HardNames HardLogic HardRules HardField HardTriple
variable {p n a : Nat}

def Small : F p → Prop
  | .atom _ => True
  | .neg f => Small f
  | .disj f g => Small f ∧ Small g
  | .next .all f | .always .all f => Small f
  | _ => False

theorem fold {α : Type} (b : Fin p) (xs : List α) (f : α → F p) :
    Small (every b xs f) ↔ ∀ x ∈ xs, Small (f x) := by
  induction xs with
  | nil => simp [every,top,Small]
  | cons x xs ih =>
    change Small (both (f x) (every b xs f)) ↔ _
    simp [both,Small,ih]

theorem lit (b : Fin p) (v : Bool) : Small (literal b v) := by
  cases v <;> simp [literal,Small]

theorem movement_small (N : Names n a p) (d : Nat) : Small (movement N d) := by
  apply (fold ..).mpr
  intro t _
  cases t <;> simp [HardStep.move,HardStep.rule,HardStep.force,change,HardField.flip,uniform,
    imp,ax,both,Small,fold,lit]

theorem fragment (M : Machine n a) (N : Names n a p) (d : Nat) (w : List Bool) :
    Small (formula M N d w) := by
  simp [formula,accepting,ag,rule,oneHot,HardSeed.seed,equals,HardStep.clock,
    HardStep.rule,HardStep.force,change,HardField.flip,uniform,top,movement_small,
    localCheck,produces,family,child,ex,ax,imp,both,anyOf,Small,fold,lit]

end ATL.Complexity.HardFragment
