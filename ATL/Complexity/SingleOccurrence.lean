import ATL.Complexity.SingleLanguage

/-! A primitive one-letter alphabet permits formulas containing
falsity alone. We also inspect the stricter reading requiring an actual
occurrence of the sole letter. Its tag differs from the falsity slot. -/
namespace ATL.Complexity.SingleLiteral
open Encoding Block.Paper BlockWriter.Primitive SingleArena
open ATSPromise ATSPromise.Syntax ATSPromise.Checked ATSRetained.Family
variable {k p : Nat} {B : Type}

def closed : Expr (Fin k) B → Prop
  | .atom _ => False
  | .bot => True
  | .imp f g | .until _ f g => closed f ∧ closed g
  | .next _ f | .always _ f => closed f

theorem occurs (f : Formula (Fin k) B) : ¬ closed (raise f) := by
  induction f <;> simp [raise,closed, *]

def language (strict : Bool) (pos : 0 < k) (w : Word) : Prop :=
  ∃ f : Expr (Fin k) (Fin 1), w = inputWord f ∧
    (strict = true → ¬ closed f) ∧ printed pos f

def notLetter (p : Nat) (w : Word) : Prop :=
  tagAt false false false w → Destination.decodedValue p (w.drop 3) = 0

theorem visit (f : Expr (Fin k) (Fin p)) (r : Word) :
    FlatSAT.visit (notLetter (p+1)) (Block.Paper.wire f) r ↔ closed f := by
  induction f generalizing r <;>
    simp [FlatSAT.visit,notLetter,tagAt,Block.Paper.wire,putTree,closed,ATSCell.indexValue, *]

def absent (w : Word) :=
  FlatSAT.every (players w).val (atoms w).val (FlatSAT.payloadOf w) (notLetter (atoms w).val)

def guard (strict : Bool) (w : Word) :=
  (atoms w).val = 2 ∧ (strict = true → ¬ absent w)

theorem check (strict : Bool) (pos : 0 < k) (f : Expr (Fin k) (Fin p)) :
    guard strict (inputWord f) ↔ p = 1 ∧ (strict = true → ¬ closed f) := by
  have a := header ⟨k,pos⟩ (putHeader (p+1) (putTree (Block.Paper.wire f) []))
  have b := header ⟨p+1,by omega⟩ (putTree (Block.Paper.wire f) [])
  dsimp only [guard,absent,inputWord,encodeFormula,putFormula,players,atoms,FlatSAT.payloadOf]
  rw [a.2.1,a.2.2,b.2.1,b.2.2,FlatSAT.every_eq,visit]
  simp

theorem guardTest {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) (strict : Bool) :
    Test C (fun i => guard strict (w i)) := by
  obtain ⟨_,m,t⟩ := dimension h
  obtain ⟨_,n,v⟩ := dimension t
  have hp := fun i => (atoms (w i)).property
  have r := FlatSAT.probes m n hp v
  have d := (Destination.read (lift (size v) n) (fun z => hp z.1) (FlatSAT.tailRead r)).2.1
  have e : Test C (fun i => absent (w i)) :=
    FlatSAT.everyTest m n hp v (P:=fun i => notLetter (atoms (w i)).val)
      ((FlatSAT.tagTest r false false false).implies (FlatSAT.numEq d (constant _ 0)))
  exact (FlatSAT.numEq n (constant C 2)).both ((Test.bit (fixed C [strict])).implies e.neg)

end ATL.Complexity.SingleLiteral
