import ATL.Complexity.PortReader

/-! Closure under the actual polynomial transducer reductions used
for SAT. Both the front end and the one-tape simulation are charged. -/
namespace ATL.Complexity.StackPort
open Encoding ATSStack

def exponent (d k : Nat) := (d+2)*k + d + 1
def slots (d k m : Nat) := 7 * 2^((m+2)^exponent d k)

theorem dominates (d k m : Nat) :
    m+2 ≤ (m+2)^exponent d k ∧ (m+2)^d ≤ (m+2)^exponent d k := by
  have pos : 0 < m+2 := by omega
  constructor
  · simpa using Nat.pow_le_pow_right (n:=m+2) pos (show 1 ≤ exponent d k by unfold exponent; omega)
  · exact Nat.pow_le_pow_right pos (by unfold exponent; omega)

theorem cost {d k m l t u : Nat} (a : t ≤ (m+2)^d) (b : l ≤ t) (c : u ≤ 2^((l+2)^k)) :
    t+1+(t+1)+1+(u+1) ≤ slots d k m := by
  have base : l+2 ≤ (m+2)^(d+2) := by
    rw [Nat.pow_add]
    have big := Nat.mul_le_mul_left ((m+2)^d)
      (Nat.pow_le_pow_left (show 2 ≤ m+2 by omega) 2)
    have pos : 0 < (m+2)^d := Nat.pow_pos (by omega)
    omega
  have cap := Nat.pow_le_pow_left base k
  rw [← Nat.pow_mul] at cap
  have maxTime : u ≤ 2^((m+2)^exponent d k) :=
    Nat.le_trans c (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans cap (Nat.pow_le_pow_right (by omega) (by unfold exponent; omega))))
  have front := Nat.le_trans a (dominates d k m).2
  have := Nat.lt_two_pow_self (n:=(m+2)^exponent d k)
  unfold slots
  omega

theorem physical (d k m : Nat) :
    Program.elapsed m (slots d k m) ≤ 2^(9*(m+2)^exponent d k) := by
  let B := (m+2)^exponent d k
  have size : m+2 ≤ B := (dominates d k m).1
  have lt : B < 2^B := Nat.lt_two_pow_self
  change 7*2^B * (2 * max m 1 + 7*2^B + 2) ≤ 2^(9*B)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (show 2 * max m 1 + 7*2^B + 2 ≤ 11*2^B by omega))
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (show 7*11 ≤ 2^7 by decide))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem preimage {L K : Language} (red : HardWriter.Reduces L K) (h : InEXPTIME K) :
    InEXPTIME L := by
  obtain ⟨f,⟨n,a,T,d,timed⟩,correct⟩ := red
  obtain ⟨k,r,b,M,dec⟩ := h
  have run : (decideOutput T M).DecidesWithin L (slots d k) := by
    intro w
    obtain ⟨t,le,stop,out⟩ := timed w
    obtain ⟨u,bound,v,first,ok⟩ := dec (T.output w t)
    obtain ⟨i,hi,read⟩ := observe T M stop u
    rw [out,correct] at ok
    exact ⟨i,Nat.le_trans hi (cost le (T.output_length w t) bound),v,read.trans first.1,ok⟩
  exact InEXPTIME.of_bound ((decideOutput T M).dtime run) 9 (exponent d k) (physical d k)

end ATL.Complexity.StackPort
