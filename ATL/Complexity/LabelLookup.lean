import ATL.Complexity.LabelCycle

/-! Exact lookup from the first label. Each positive round shortens
the round trip by two ticks. The final round restores the register. -/
namespace ATL.Complexity.LabelLookup
open Encoding AtomRegister LabelControl LabelShuttle RegionTape DecisionLink TickPath
  LabelCycle BinaryCounter Decrement

def ticks (i k : Int) (w : Nat) : Nat → Nat
  | 0 => time i k w + (2*w+2)
  | n+1 => time i k w + ticks (i+1) k w n

theorem exactCost (i k : Int) (w n : Nat) (room : i+n < k) :
    ticks i k w n + n*(n+1) = (n+1)*time i k w + (2*w+2) := by
  induction n generalizing i with
  | zero => simp [ticks]
  | succ n ih =>
    have h := ih (i+1) (by omega)
    have e : time i k w = time (i+1) k w + 2 := by unfold time; omega
    rw [ticks,e,Nat.mul_add (n+1) _ 1,Nat.succ_mul (n+1) (time (i+1) k w+2),
      Nat.mul_add (n+1) (time (i+1) k w) 2,Nat.succ_mul n (n+1)]
    omega

variable (s : Tape 21) (i k : Int) (os bs : Word)

theorem iterate (n : Nat) (num : value bs = n) (eq : os.length = bs.length)
    (room : i+n < k) (clear : gap s i k)
    (start : s k = fence) (stop : unpack (s (k+os.length+1)) = none)
    (labels : ∀ j : Int, i ≤ j → j ≤ i+n → ∃ b, s j = .input b) :
    Path machine ⟨0,i,field s k os bs⟩ (ticks i k os.length n)
      ⟨7,i+n,field s k os os⟩ := by
  induction n generalizing i bs with
  | zero =>
    have z := round s i k os bs eq (by omega) clear start stop (labels i (by omega) (by omega))
    rw [(borrow_iff bs).mpr num] at z
    rw [Int.natCast_zero,Int.add_zero]
    exact z
  | succ n ih =>
    obtain ⟨a,b⟩ := positive bs (by omega)
    have z := round s i k os bs eq (by omega) clear start stop (labels i (by omega) (by omega))
    simp only [a,Bool.not_false,if_true,Nat.add_zero] at z
    have r := ih (i+1) (predBits bs) (by omega) (by simpa using eq) (by omega)
      (fun j l u => clear j (by omega) u)
      (fun j l u => labels j (by omega) (by omega))
    rw [ticks,show i+((n+1 : Nat) : Int) = i+1+n by omega]
    exact join z r

theorem call (n : Nat) (num : value os = n)
    (room : i+n < k) (clear : gap s i k)
    (start : s k = fence) (stop : unpack (s (k+os.length+1)) = none)
    (labels : ∀ j : Int, i ≤ j → j ≤ i+n → ∃ b, s j = .input b)
    (bits : ∀ j : Nat, j < os.length → s (k+os.length-j) = .input os[j]!) :
    Call machine i s (ticks i k os.length n) true (i+n) s := by
  have p := iterate s i k os os n num rfl room clear start stop labels
  rw [AtomRegister.identity s k os bits] at p
  exact ⟨7,p,rfl⟩

end ATL.Complexity.LabelLookup
