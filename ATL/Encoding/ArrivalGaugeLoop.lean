import ATL.Encoding.ArrivalGaugeIncrement

/-! Iterating a binary increment on either a minimal or a padded word.
The clock depends on the lengths actually visited by the loop. -/
namespace ATL.Encoding.Listed.Forward.Gauge
open Wire.Pull.Header Stack Ticket

def cost : Nat → Word → Nat
  | 0,_ => 0
  | n+1,a => (2*a.length+3) + cost n (advanceBits a)

def iterate : Nat → Word → Word
  | 0,a => a
  | n+1,a => iterate n (advanceBits a)

theorem loop (j : Job) (f : Bank Word) (n s : Nat) (a : Word) :
    Local.run (prog j) (cost n a) (ready f n s a) = ready f 0 (s+n) (iterate n a) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    rw [cost,Local.add,one,ih,iterate,show s+1+n = s+(n+1) by omega]

theorem cost_le (n : Nat) (a : Word) : cost n a ≤ n*(2*(a.length+n)+3) := by
  induction n generalizing a with
  | zero => simp [cost]
  | succ n ih =>
    have g : (advanceBits a).length ≤ a.length+1 := by
      simpa only [advanceBits,List.length_reverse] using growth a.reverse
    rw [cost,Nat.succ_mul n]
    conv => rhs; rw [Nat.add_comm]
    exact Nat.add_le_add (by omega) (Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (by omega)))

theorem last (n : Nat) (a : Word) : iterate (n+1) a = advanceBits (iterate n a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih _

theorem minimal (n : Nat) : iterate n [] = (build n).digits.reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [last,ih,advanceBits,List.reverse_reverse]; rfl

theorem padded (u n : Nat) (h : n < u) :
    iterate n (List.replicate (indexWidth u) false) = Tags.field u (build n) := by
  induction n with
  | zero => simp [iterate,Tags.field,build]
  | succ n ih =>
    rw [last,ih (by omega)]
    exact digits (Ticket.succ (initial (by omega : n < u)) (by omega)) h

end ATL.Encoding.Listed.Forward.Gauge
