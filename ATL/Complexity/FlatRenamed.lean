import ATL.Complexity.FlatWide

/-! Renaming uses direct images of masks. Truth for the paper syntax is the existing strategic interpretation, including inclusive Release. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

variable (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))

open Classical in
noncomputable def image (c : Vector Bool k) : Vector Bool n :=
  Vector.ofFn fun i => decide (Formula.imagePlayers σ (InputFormula.members c) i)

theorem members_image (c : Vector Bool k) :
    InputFormula.members (image σ c) = Formula.imagePlayers σ (InputFormula.members c) := by
  funext i; simp [InputFormula.members,image]

noncomputable def rename : Wide k p → Wide n p
  | .atom a => .atom a
  | .neg f => .neg (rename f)
  | .disj f g => .disj (rename f) (rename g)
  | .next c f => .next (image σ c) (rename f)
  | .always c f => .always (image σ c) (rename f)
  | .until c f g => .until (image σ c) (rename f) (rename g)
  | .release c f g => .release (image σ c) (rename f) (rename g)

theorem wide (f : Tree k p) : eval true σ M f = ATSWide.meaning M (rename σ (ATSWide.read f)) := by
  induction f with
  | next c g ih =>
    funext s
    simp only [ATSWide.read,rename,ATSWide.meaning,members_image,eval,ih]
    exact propext (M.strategic_next_iff_cpre _ _ _)
  | «until» c f g ih jh =>
    funext s
    cases e : ATSWide.marked f <;>
      simp only [ATSWide.read,e,Bool.false_eq_true,if_false,if_true,rename,ATSWide.meaning,
        members_image,eval,ih,jh,pairKind,Bool.true_and,release_iff,Function.comp_apply] <;> rfl
  | _ =>
    funext s
    simp only [ATSWide.read,rename,ATSWide.meaning,members_image,eval, *] <;> rfl

end ATL.Complexity.FlatSAT.Temporal
