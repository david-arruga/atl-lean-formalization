import ATL.Semantics

/-! Simultaneous substitution of state formulas for atoms, including under strategic modalities. -/
namespace ATL.Formula
variable {Agent A B D : Type}

def subst (σ : A → Formula Agent B) : Formula Agent A → Formula Agent B
  | .atom a => σ a
  | .neg f => .neg (subst σ f)
  | .disj f g => .disj (subst σ f) (subst σ g)
  | .next C f => .next C (subst σ f)
  | .always C f => .always C (subst σ f)
  | .until C f g => .until C (subst σ f) (subst σ g)

@[simp] theorem subst_atom_id (f : Formula Agent A) : f.subst Formula.atom = f := by
  induction f <;> simp_all [subst]

theorem subst_comp (σ : A → Formula Agent B) (τ : B → Formula Agent D) (f : Formula Agent A) :
    (f.subst σ).subst τ = f.subst (fun a => (σ a).subst τ) := by
  induction f <;> simp_all [subst]

end ATL.Formula

namespace ATL.Model
variable {Agent State A B : Type} (M : Model Agent State B)

def revalue (V : State → A → Prop) : Model Agent State A := { M.toGame with label := V }

/-- Reading an atom as the truth set of its replacement gives precisely the
truth set of the substituted formula. The game and all strategy spaces are shared. -/
theorem satisfies_subst (σ : A → Formula Agent B) (f : Formula Agent A) :
    M.Satisfies (f.subst σ) = (M.revalue (fun s a => M.Satisfies (σ a) s)).Satisfies f := by
  induction f with
  | atom a => rfl
  | neg f ih | next _ f ih | always _ f ih =>
    funext s; simp only [Formula.subst, Satisfies, ih] <;> rfl
  | disj f g ih jh | «until» _ f g ih jh =>
    funext s; simp only [Formula.subst, Satisfies, ih, jh] <;> rfl

end ATL.Model
