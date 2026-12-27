import ATL.Complexity.ATSWideMeaning
import ATL.Complexity.FlatSyntax

/-! Interpret the original and the marked binary modality under a faithful renaming. Boolean guards need no temporal interpretation after the first step. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}
open ATSPromise.Syntax
variable (R : Bool)

open Classical in
noncomputable def kind (k : Nat) (u : Word) : Kind :=
  if modal u then .step else if unaryG u then .globally else
    if R = true ∧ tagAt false true false (body k u) then .release else .reach

def pairKind (f : Tree k p) := if R && ATSWide.marked f then Kind.release else Kind.reach

theorem kind_binary (c : Vector Bool k) (f g : Tree k p) (r : Word) :
    kind R k (putTree (.until c f g) r) = pairKind R f := by
  unfold kind
  rw [untilBody]
  cases f <;> simp [pairKind,ATSWide.marked,modal,unaryG,tagAt,putTree]

variable (σ : Fin k → Fin n) (M : Model (Fin n) S (Fin p))
def eval : Tree k p → S → Prop
  | .atom a, s => M.label s a
  | .neg f, s => ¬eval f s
  | .disj f g, s => eval f s ∨ eval g s
  | .next c f, s => M.Enforces (Formula.imagePlayers σ (InputFormula.members c)) s
      (fun v => eval f (v 1))
  | .always c f, s => M.Enforces (Formula.imagePlayers σ (InputFormula.members c)) s
      (fun v => ∀ i, eval f (v i))
  | .until c f g, s => M.Enforces (Formula.imagePlayers σ (InputFormula.members c)) s
      (fun v => watch (pairKind R f) (eval f ∘ v) (eval g ∘ v))

theorem original (f : Tree k p) :
    eval false σ M f = M.Satisfies (f.decode.renamePlayers σ) := by
  induction f <;> funext s <;>
    simp only [eval,InputFormula.decode,Formula.renamePlayers,Model.Satisfies, *] <;> rfl

end ATL.Complexity.FlatSAT.Temporal
