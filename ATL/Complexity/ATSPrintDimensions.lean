import ATL.Complexity.ATSReplaySetupTransfer

/-! Common dimension estimates for both concrete verifier writers.
The constants include the verifier's number of states and work
letters. The horizon exponent is independent of the source length. -/
namespace ATL.Complexity.ATSPrintDimensions
open Encoding ATSVerifier ATSVerifier.Family

structure Fits (B M N P Q : Nat) : Prop where
  m : M ≤ B
  n : N ≤ B
  p : P ≤ B
  q : Q ≤ B
  total : M+N+P+Q+1 ≤ B

theorem of_total {B m n p q : Nat} (h : m+n+p+q+1 ≤ B) : Fits B m n p q :=
  ⟨by omega,by omega,by omega,by omega,h⟩

def C (n a : Nat) := Bounded.multiplier n a + factor n a + 3
def coefficient (n a : Nat) := 192*(C n a+1)^2
def degree (n a j : Nat) := (coefficient n a).log2+1+j*4

theorem absorb (c N i : Nat) : c*(N+2)^i ≤ (N+2)^(c.log2+1+i) := by
  rw [Nat.pow_add (N+2) (c.log2+1) i]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_left (by omega) _))

theorem common (n a j N : Nat) :
    12*(C n a+1)^2*((N+2)^j+1)^4 ≤ (N+2)^(degree n a j) := by
  apply Nat.le_trans _ (absorb (coefficient n a) N (j*4))
  rw [coefficient,Nat.pow_mul]
  have z : ((N+2)^j+1)^4 ≤ 2^4*((N+2)^j)^4 := by
    rw [← Nat.mul_pow]
    have := Nat.pow_pos (n:=j) (show N+2 > 0 by omega)
    exact Nat.pow_le_pow_left (by omega) _
  apply Nat.le_trans (Nat.mul_le_mul_left _ z)
  rw [← Nat.mul_assoc,show 2^4=16 by decide,Nat.mul_comm _ 16,
    ← Nat.mul_assoc 16 12]
  exact Nat.le_refl _

theorem step_bound (n a H : Nat) :
    12*(ATSSequential.cap n a H+1)^2 ≤ 12*(C n a+1)^2*(H+1)^4 := by
  have t : 1 ≤ (H+1)^2 := Nat.one_le_pow _ _ (by omega)
  have f : factor n a+3 ≤ C n a := by unfold C; omega
  have b : ATSSequential.cap n a H+1 ≤ (C n a+1)*(H+1)^2 := by
    have := Nat.mul_le_mul_right ((H+1)^2) f
    rw [ATSSequential.cap,Nat.add_mul (C n a),Nat.one_mul]
    omega
  rw [Nat.mul_assoc 12,show 4=2*2 by decide,Nat.pow_mul (H+1),← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)

theorem one_bound (n a H : Nat) :
    10*(Bounded.multiplier n a*(H+1)^3)+3 ≤ 12*(C n a+1)^2*(H+1)^4 := by
  have t : 1 ≤ (H+1)^4 := Nat.one_le_pow _ _ (by omega)
  have f : Bounded.multiplier n a + 1 ≤ (C n a+1)^2 :=
    Nat.le_trans (show _ ≤ C n a+1 by unfold C; omega) (Nat.le_self_pow (by decide) _)
  have b := Nat.mul_le_mul_right ((H+1)^4) f
  rw [Nat.add_mul,Nat.one_mul] at b
  have h := Nat.mul_le_mul_left (Bounded.multiplier n a)
    (Nat.pow_le_pow_right (show H+1 > 0 by omega) (show 3 ≤ 4 by decide))
  rw [Nat.mul_assoc 12]
  omega

end ATL.Complexity.ATSPrintDimensions
