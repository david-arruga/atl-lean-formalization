import ATL.Satisfiability.BlockInput

/-! A syntax bound independent of the physical scanner. Nested
universal tests keep the frame linear in the declared alphabet.
The input encoding charges unary headers even for unused atoms. -/
namespace ATL.Block
variable {A : Type} {p : Nat}

theorem xs_size (C : A → Prop) (f : One A) (d : Nat) :
    (xs C f d).nodeCount = f.nodeCount+d := by
  induction d <;> simp [xs,Formula.nodeCount,Nat.add_assoc, *]

theorem check_size (d : Nat) :
    (schedule (A:=A) d).nodeCount = 13*d+7 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [schedule,Formula.conj,Formula.nodeCount,Formula.nodeCount,Formula.nodeCount,
      Formula.nodeCount,Formula.nodeCount,Formula.nodeCount,ih]
    change 7+1+1+(_+1+1)+1+1 = _
    omega

theorem frame_size (d : Nat) :
    (frame (A:=A) d).nodeCount = 13*d+29 := by
  simp only [frame,law,Formula.conj,Formula.imp,Formula.nodeCount,check_size,
    show (mark (A:=A)).nodeCount = 7 from rfl]
  omega

theorem code_size (f : Formula A (Fin p)) :
    (code f).nodeCount ≤ (2*p+21)*f.nodeCount := by
  induction f <;>
    simp only [code,Formula.conj,Formula.imp,Formula.nodeCount,xs_size,
      show (mark (A:=A)).nodeCount = 7 from rfl,show (bit (A:=A)).nodeCount = 1 from rfl,
      Nat.mul_add,Nat.mul_one,width,slot] <;> omega

theorem size (f : Formula A (Fin p)) :
    (translate f).nodeCount ≤ (2*p+21)*f.nodeCount + 26*p + 59 := by
  have := code_size f
  simp only [translate,Formula.conj,Formula.nodeCount,frame_size]
  omega

end ATL.Block
