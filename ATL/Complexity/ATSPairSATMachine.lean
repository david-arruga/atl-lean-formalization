import ATL.Complexity.ATSPairSATCheck
import ATL.Complexity.ATSStackSimulation

/-! Total time in the original one-tape machine model. The pair
encoding contains at least twice the query length and a separator.
A missing separator or incomplete first field never reaches SAT. -/
namespace ATL.Complexity.ATSPairSAT
open Encoding ATSStack ATSVerifier.Family

def stackClock (N : Nat) := 17*(N+1)^2

theorem pair_cost (w z : Word) :
    3*(w.length+1)+1+64*(w.length+1)^2 ≤ stackClock (pair w z).length := by
  have a : w.length+1 ≤ (w.length+1)^2 := Nat.le_self_pow (by decide) _
  have b : 2*(w.length+1) ≤ (pair w z).length+1 := by
    rw [pair,putHeader_length,List.length_append]
    omega
  have c := Nat.pow_le_pow_left b 2
  rw [Nat.mul_pow] at c
  unfold stackClock
  omega

theorem stack_decides : program.DecidesWithin language stackClock := by
  intro u
  cases e : splitPair u with
  | none =>
    obtain ⟨t,l,x⟩ := rejects_failure u e
    have a : u.length+1 ≤ (u.length+1)^2 := Nat.le_self_pow (by decide) _
    refine ⟨t,by unfold stackClock; omega,false,x,?_⟩
    unfold language
    rw [check,e]
  | some a =>
    obtain ⟨w,z⟩ := a
    rw [(split_iff ..).mp e]
    obtain ⟨t,l,x⟩ := checks_pair w z
    exact ⟨t,Nat.le_trans l (pair_cost w z),_,x,Iff.rfl⟩

theorem quartic (N : Nat) : Program.elapsed N (stackClock N) ≤ 306*(N+2)^4 := by
  have a := Nat.pow_le_pow_left (show N+1 ≤ N+2 by omega) 2
  have b : 2*max N 1+2 ≤ (N+2)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add]
    omega
  have c : stackClock N ≤ 17*(N+2)^2 := Nat.mul_le_mul_left 17 a
  have h : 2*max N 1+stackClock N+2 ≤ 18*(N+2)^2 := by omega
  have t := Nat.mul_le_mul c h
  rw [Nat.mul_mul_mul_comm,← Nat.pow_add] at t
  exact t

theorem machine :
    program.compile.DecidesWithin language (fun N => 306*(N+2)^4) :=
  (program.compile_decides stack_decides).mono quartic

theorem polynomial : InP language := by
  refine ⟨13,_,_,program.compile,machine.mono ?_⟩
  intro N
  rw [show 13 = 9+4 by decide,Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 306 ≤ 2^9)
    (Nat.pow_le_pow_left (by omega) _))

end ATL.Complexity.ATSPairSAT
