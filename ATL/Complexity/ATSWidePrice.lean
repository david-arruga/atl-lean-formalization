import ATL.Complexity.ATSWideSyntax

/-! Compare canonical codes with charging a fresh three-bit
constructor for Release. Wrappers preserve the two children without
duplicating either tree. Atom widths are explicit. -/
namespace ATL.Complexity.ATSWide
open Encoding
variable {k p : Nat}

def plain (w : Nat) : Tree k p → Nat
  | .atom _ => 3+w
  | .neg f => 3+plain w f
  | .disj f g => 3+plain w f+plain w g
  | .next _ f | .always _ f => 3+k+plain w f
  | .until _ f g | .release _ f g => 3+k+plain w f+plain w g

theorem comparison (f : Tree k p) (w : Nat) :
    plain w f ≤ price w f ∧ price w f ≤ (7+w)*plain w f := by
  have bound : k ≤ (7+w)*k := Nat.le_mul_of_pos_left k (by omega)
  induction f <;> simp only [plain,price,Nat.mul_add,Nat.mul_comm _ 3] <;> omega

theorem binary (f : Tree k p) (a : Fin p) :
    (putTree (pack a f) []).length ≤ (7+indexWidth p)*plain (indexWidth p) f := by
  rw [length,List.length_nil,Nat.add_zero]
  exact (comparison ..).2

theorem injective (a : Fin p) (f g : Tree k p) (h : pack a f = pack a g) : f = g := by
  induction f generalizing g <;> cases g <;> simp only [pack,InputFormula.atom.injEq,
    InputFormula.neg.injEq,InputFormula.disj.injEq,InputFormula.next.injEq,
    InputFormula.always.injEq,InputFormula.until.injEq] at h <;> grind

end ATL.Complexity.ATSWide
