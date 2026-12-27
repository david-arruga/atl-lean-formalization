import ATL.Complexity.ATSRoundWitnessVerify
import ATL.Complexity.ATSStackSimulation

/-! Split the outer verifier pair first. The clock below depends only
on the entire incoming word length, including on malformed inputs.
The finite stack compiler then supplies a first-halt one-tape decider. -/
namespace ATL.Complexity.ATSRoundWitness
open Encoding ATSStack ATSVerifier.Family
variable {n a : Nat} (M : Machine n a) (k : Nat)

def mirrored (a : Nat) := Program.mirror (link (a:=a)) none wire

def program := ATSPairSAT.reader.join (verifier M k) (fun _ => true) (mirrored a)

theorem aligned (u z : Word) :
    (verifier M k).enter (mirrored a) (ATSPairSAT.state .done 0 z [] u).stacks =
      start (n:=n) (a:=a) k u z :=
  Program.enter_before _ _ _ (Ordinary.program M) (fun _ => true) link _ (enter k u z)

def degree (k d : Nat) := max 1 (max k d) + 6

theorem length_cost (k d : Nat) (u z : Word) :
    3*(u.length+1)+1+verifyClock k d u.length z.length ≤
      ((pair u z).length+2)^(degree k d) := by
  let N := (pair u z).length
  let t := max 1 (max k d)
  have f : u.length+z.length ≤ N := by
    dsimp only [N,pair]; rw [putHeader_length,List.length_append]; omega
  have p := Nat.pow_le_pow_right (show N+2 > 0 by omega) (show 1 ≤ t by unfold t; omega)
  rw [Nat.pow_one] at p
  have q := Nat.pow_le_pow_right (show N+2 > 0 by omega) (show k ≤ t by unfold t; omega)
  have r := Nat.pow_le_pow_right (show N+2 > 0 by omega) (show d ≤ t by unfold t; omega)
  have b := Nat.mul_le_mul_left ((N+2)^t)
    (Nat.pow_le_pow_left (show 2 ≤ N+2 by omega) 6)
  have c := Nat.pow_le_pow_left (show u.length+2 ≤ N+2 by omega) k
  have e := Nat.pow_le_pow_left (show u.length+z.length+2 ≤ N+2 by omega) d
  change _ ≤ (N+2)^(t+6)
  rw [Nat.pow_add (N+2) t 6]
  unfold verifyClock frontClock
  omega

theorem decides {V : Language} {d : Nat} (dec : M.DecidesWithin V (fun i => (i+2)^d)) :
    (program M k).DecidesWithin (language V k) (fun N => (N+2)^(degree k d)) := by
  intro r
  cases e : ATSPairSAT.splitPair r with
  | none =>
    obtain ⟨y,h,g⟩ := ATSPairSAT.on_failure r e
    have p := ATSPairSAT.reader.join_path (verifier M k) (fun _ => true) (mirrored a) h
    rw [← Program.join_initial] at p
    obtain ⟨i,l,j⟩ := p
    rw [Program.runFrom_initial] at j
    have t : r.length+2 ≤ (r.length+2)^(degree k d) := Nat.le_self_pow (by unfold degree; omega) _
    refine ⟨i,by dsimp only; omega,false,?_,by simp [language,e]⟩
    rw [Program.observe,program,j]
    change Program.stopOrPass (fun _ => true) y.control (ATSPairSAT.reader.answer y.control) = _
    rw [g]
    rfl
  | some x =>
    obtain ⟨u,z⟩ := x
    rw [(ATSPairSAT.split_iff ..).mp e]
    obtain ⟨y,b,q,h,v⟩ := verify M k dec u z
    rw [← aligned M k u z] at q
    have p := ATSPairSAT.reader.join_continue (verifier M k) (fun _ => true)
      (mirrored a) (ATSPairSAT.on_pair u z) rfl rfl q
    rw [← Program.join_initial] at p
    obtain ⟨i,l,j⟩ := p
    rw [Program.runFrom_initial] at j
    refine ⟨i,Nat.le_trans l (length_cost ..),b,?_,v.trans (language_pair ..).symm⟩
    rw [Program.observe,program,j]
    exact h

end ATL.Complexity.ATSRoundWitness
