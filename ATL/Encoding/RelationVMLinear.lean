import ATL.Encoding.RelationVMEndpoint

namespace ATL.Encoding.Listed.Relation.VM
open RelationCheck Forward

variable {α : Type} {q r p : Nat}

theorem exprLinear (f : α → Nat) (x : Expr α) :
    x.time f ≤ 2*(x.bits f).length := by
  induction x <;> simp only [Expr.bits,Expr.time,List.length_append,List.length_cons,
    List.length_nil,putHeader_length] <;> omega

/-- Each store leaves four credits. These pay for the two matrix
traversals at the next barrier, including a full old matrix. -/
theorem emitLinear (f : α → Nat) (xs : List (Expr α)) :
    emitTime f xs + 4*xs.length ≤ 2*(emitAll f xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := exprLinear f x
    rw [show emitAll f (x::xs) = (x.bits f ++ emit) ++ emitAll f xs from rfl,
      List.length_append,List.length_append,show emit.length = 4 from rfl,
      show emitTime f (x::xs) = x.time f+4+emitTime f xs from rfl,List.length_cons]
    omega

theorem stageLinear (f : α → Nat) (xs : List (Expr α)) (n : Nat) (h : n ≤ xs.length) :
    ticks f xs n ≤ 2*(stage f xs).length := by
  have := emitLinear f xs
  rw [ticks,stage,List.length_append,show barrier.length = 4 from rfl]
  omega

variable (X : Table q p) (Y : Table r p) (back : Bool)

theorem roundsLinear (n : Nat) :
    duration X Y back n ≤ 2*(rounds X Y back n).length := by
  induction n with
  | zero =>
    rw [duration,Nat.zero_mul,Nat.add_zero,rounds]
    exact stageLinear _ _ _ (Nat.zero_le _)
  | succ n ih =>
    have b : cycleTime X Y back ≤ 2*(cycleBits X Y back).length :=
      stageLinear addr (sweep X Y back) (q*r) (by simp [sweep])
    rw [duration,Nat.succ_mul,← Nat.add_assoc,rounds,List.length_append,Nat.mul_add]
    exact Nat.add_le_add ih b

theorem linear (s : Fin q) (t : Fin r) :
    time X Y back s t ≤ 2*(program X Y back s t).length := by
  have := roundsLinear X Y back (q*r)
  rw [program,time,List.length_append,List.length_cons,putHeader_length,List.length_nil]
  omega

def evalCode (w : Word) : Option Bool :=
  let c := Local.execute prog (2*w.length) (ready w [] [] [])
  if c.pc == .done then c.data.bits.head? else none

theorem eval_eq (s : Fin q) (t : Fin r) :
    evalCode (program X Y back s t) = some (answer X Y back s t) := by
  have g := Local.extend prog (first X Y back s t).1 rfl (linear X Y back s t)
  unfold evalCode
  rw [Local.agrees]
  unfold boot at g
  rw [g]
  rfl

theorem clock (z : Instance) :
    let a := installed (code z back)
    let n := 2*steps z back
    2*(code z back).length ≤ n ∧ n ≤ 4*(code z back).length ∧
    (∀ j, Local.stopped prog (Local.after prog j a).phase = true ↔ n ≤ j) ∧
    (Local.after prog n a).tapes.bits = Physical.place [decision z back] := by
  have g := physical (table (lhs z) (selected z)) (table (rhs z) (selected z)) back z.left.start z.point
  have lo : (code z back).length ≤ steps z back := programSize ..
  have hi : steps z back ≤ 2*(code z back).length := linear ..
  exact ⟨by omega,by omega,g.2.1,g.2.2⟩

end ATL.Encoding.Listed.Relation.VM
