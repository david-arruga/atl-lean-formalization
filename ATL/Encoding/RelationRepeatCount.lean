import ATL.Encoding.RelationSweepCost

/-! Materialize the number of synchronous sweeps in unary from the
two counters left by the seed writer. Restore the width for addressing. -/
namespace ATL.Encoding.Listed.Relation.VM.RepeatCount
open Forward Stack Script
open AddressWriter (ones)

def build := Cmd.loop (fun h => h.left.isSome)
  (doOp {idle with left := .pop} ⋄ Framed.width ⋄ Framed.restore)

def ticks (q r : Nat) := (4*r+4)*q+1

theorem unary (n : Nat) : Stack.unary n = ones n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Stack.unary,ih,ones,ones,List.replicate_succ]

theorem count (q r : Nat) (o : Word) :
    Runs build (Framed.ready {} (Stack.unary q) [] r o)
      (Framed.ready {} [] [] r (ones (q*r) ++ o)) (ticks q r) := by
  induction q generalizing o with
  | zero => simp only [Nat.zero_mul,ticks,Nat.mul_zero]; exact .stop rfl
  | succ q ih =>
    have a := Framed.widthRun {} (Stack.unary q) [] r 0 0 o
    have b := Framed.restoreRun {} (Stack.unary q) [] 0 0 r (ones r ++ o)
    rw [Nat.zero_add] at a b
    rw [show ticks (q+1) r = 1+(1+((2*r+1)+(2*r+1)))+ticks q r by
      unfold ticks; rw [Nat.mul_succ]; omega,Nat.succ_mul,ones,AddressWriter.copies,List.append_assoc]
    exact .more rfl (.seq (.act _ _) (.seq a b)) (ih _)

def time (q r : Nat) := 2*(ticks q r+1)

theorem first (q r : Nat) :
    (Cell.device build).First (Cell.launch build (Physical.place (Stack.unary q)) (Physical.place [])
      (Physical.place (Stack.unary r)) (Physical.place [])) (time q r)
      (Local.install (exitAt build (Framed.ready {} [] [] r (Stack.unary (q*r))))) := by
  have g := count q r []
  rw [List.append_nil] at g
  rw [unary r,unary (q*r)]
  exact Script.physical g

end ATL.Encoding.Listed.Relation.VM.RepeatCount
