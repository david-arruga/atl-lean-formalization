import ATL.Complexity.LiteralReduction

/-! No player is added by expanding Boolean syntax or by recording
one source state in a whole block. The input may contain no atoms. -/
namespace ATL.Complexity.SingleLiteral
open Encoding Block.Paper BlockWriter.Primitive SingleArena
variable {k p : Nat} {B : Type}

def mentions : Expr (Fin k) B → Fin k → Prop
  | .atom _, _ | .bot, _ => False
  | .imp f g, a => mentions f a ∨ mentions g a
  | .next C f, a | .always C f, a => C a ∨ mentions f a
  | .until C f g, a => C a ∨ mentions f a ∨ mentions g a

theorem raised (f : Formula (Fin k) B) (a : Fin k) :
    mentions (raise f) a ↔ f.support a := by
  induction f <;> simp [raise,mentions,Formula.support, *]

theorem expanded (f : Expr (Fin k) (Fin p)) (a : Fin k) :
    (expand (wire f)).decode.support a ↔ mentions f a := by
  induction f <;>
    simp [expand,wire,mentions,InputFormula.decode,leaf,members,Formula.support, *]

noncomputable def image (f : Expr (Fin k) (Fin p)) := raise (tree f).decode

theorem support (f : Expr (Fin k) (Fin p)) :
    mentions (image f) = mentions f := by
  funext a
  apply propext
  rw [image,raised,tree,Block.Input.exactTree,Block.support,expanded]

theorem image_sat (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    printed pos (image f) ↔ printed pos f := SingleLanguage.preserves pos f

theorem expanded_size (f : Expr (Fin k) (Fin p)) :
    (expand (wire f)).decode.nodeCount ≤ 5 * nodes f := by
  induction f <;>
    simp only [wire,expand,InputFormula.decode,nodes,Formula.nodeCount,leaf,Fin.val_succ,
      Nat.succ_ne_zero,if_false,Fin.val_zero,if_true,Nat.mul_add] <;> omega

theorem image_size (f : Expr (Fin k) (Fin p)) :
    nodes (image f) ≤ 3*((2*(p+1)+21)*(5*nodes f)+26*(p+1)+59) := by
  apply Nat.le_trans (raise_size _)
  rw [tree,Block.Input.exactTree]
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Block.size _) (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (expanded_size f)) _) _)

end ATL.Complexity.SingleLiteral
