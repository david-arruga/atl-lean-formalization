import ATL.Encoding.ArrivalCommonStrideCell

/-! A cell-level output bound for prepared inputs. The bound is derived
from physical passes. It does not account for computing the plan. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride
open Blocks

theorem ledger (n w b : Nat) :
    time n w b = b+4 + n*w*(3*b+5) + n*(2*b+5) := by
  simp only [time,blockTime,Nat.mul_add,Nat.mul_comm 2 b,
    Nat.mul_comm 3 b,← Nat.mul_assoc,Nat.mul_succ,Nat.mul_zero]
  omega

theorem charge (n w b : Nat) (hn : 0 < n) (hw : 0 < w) (hb : 0 < b) :
    6*(n*w*(1+b)) ≤ 2*time n w b ∧ 2*time n w b ≤ 20*(n*w*(1+b)) := by
  have en : n ≤ n*w := Nat.le_mul_of_pos_right _ hw
  have eb : b ≤ n*w*b := Nat.le_mul_of_pos_left _ (Nat.mul_pos hn hw)
  have f := Nat.mul_le_mul_right (2*b+5) en
  have g : n*w ≤ n*w*b := Nat.le_mul_of_pos_right _ hb
  rw [ledger]
  have e (p a c : Nat) : p*(a*b+c) = a*(p*b)+p*c := by
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm p a,Nat.mul_assoc]
  rw [e,e] at f
  rw [e,e,Nat.mul_add (n*w) 1,Nat.mul_one]
  omega

variable {k : Nat}

theorem products (d : Menus k) (a : Fin k) : 0 < before d a ∧ 0 < after d a := by
  have h := entries_pos d
  rw [factor d a] at h
  exact ⟨(Nat.pos_of_mul_pos_right h),(Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left h))⟩

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

theorem volume :
    (plan x s a i).blocks * (plan x s a i).span = work x s a i := by
  have h := congrArg List.length (values x s a i)
  simp only [cell,List.length_map] at h
  exact (count (x.rows s).menus a i (Direct.base x s)).symm.trans h

theorem budget :
    let units := work x s a i * (1+indexWidth x.game.copies.length)
    6*units ≤ (plan x s a i).ticks ∧ (plan x s a i).ticks ≤ 20*units := by
  rw [← volume]
  obtain ⟨hn,hw⟩ := products (x.rows s).menus a
  exact charge _ _ _ hn hw (indexWidth_pos _)

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
