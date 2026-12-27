import ATL.Complexity.BlockPrimitiveMap
import ATL.Satisfiability.BlockPrimitiveRead

/-! Validate the primitive source language on all words. A negation
tag is not part of this grammar, even inside another operand. -/
namespace ATL.Complexity.BlockWriter.Primitive
open Encoding ATL.Block.Paper ATSPromise ATSPromise.Syntax ATSPromise.Checked
variable {k p : Nat}

def allowed (w : Word) := ¬ tagAt false false true w

theorem noNeg (f : InputFormula k (p+1)) (r : Word) :
    FlatSAT.visit allowed f r ↔ (Block.Paper.parse f).isSome := by
  induction f generalizing r <;>
    simp [FlatSAT.visit,allowed,tagAt,putTree,Block.Paper.parse, *]
  case disj f g _ _ => cases Block.Paper.parse f <;> cases Block.Paper.parse g <;> simp
  case next _ f _ => cases Block.Paper.parse f <;> rfl
  case always _ f _ => cases Block.Paper.parse f <;> rfl
  case «until» _ f g _ _ => cases Block.Paper.parse f <;> cases Block.Paper.parse g <;> simp

def valid (w : Word) := FlatSAT.shape w ∧
  FlatSAT.every (players w).val (atoms w).val (FlatSAT.payloadOf w) allowed

theorem validTree (f : InputFormula k (p+1)) (pos : 0 < k) :
    valid (encodeFormula ⟨k,p+1,f⟩) ↔ (Block.Paper.parse f).isSome := by
  have a := header ⟨k,pos⟩ (putHeader (p+1) (putTree f []))
  have b := header ⟨p+1,by omega⟩ (putTree f [])
  rw [valid,and_iff_right (FlatSAT.framed _ pos)]
  dsimp only [encodeFormula,putFormula,players,atoms,FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.1,b.2.2,FlatSAT.every_eq,noNeg]

theorem validWord (f : Expr (Fin k) (Fin p)) (pos : 0 < k) : valid (inputWord f) := by
  rw [inputWord,validTree _ pos,parse_wire]
  rfl

theorem reading {w : Word} (h : valid w) :
    ∃ r b, 0 < r ∧ ∃ f : Expr (Fin r) (Fin b), w = inputWord f := by
  obtain ⟨t,_,e⟩ := FlatSAT.parse w h.1
  have aux {k n : Nat} (x : InputFormula k n) (pos : 0 < k)
      (a : valid (encodeFormula ⟨k,n,x⟩)) :
      ∃ b, ∃ f : Expr (Fin k) (Fin b), encodeFormula ⟨k,n,x⟩ = inputWord f := by
    cases n with
    | zero => exact (Nat.not_lt_zero _ (FormulaInput.atoms_pos ⟨k,0,x⟩)).elim
    | succ n =>
      obtain ⟨f,g⟩ := Option.isSome_iff_exists.mp ((validTree x pos).mp a)
      exact ⟨n,f,by rw [inputWord,wire_parse g]⟩
  obtain ⟨b,f,d⟩ := aux t (players w).property (e ▸ h)
  exact ⟨_,b,(players w).property,f,e.trans d⟩

end ATL.Complexity.BlockWriter.Primitive
