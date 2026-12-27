import ATL.Complexity.ATSReplayRawScale
import ATL.Complexity.ATSReplayRawMask

/-! Running the unary multiplier exactly d+1 times leaves the last
two powers on designated tracks. The geometric time bound covers
every round, even if the remaining word is already too short. -/
namespace ATL.Complexity.ATSOracleTape.Raw
open Encoding ATSStack
variable {d : Nat}

theorem scale_cost (b l : Nat) (hb : 2 ≤ b) (hl : 1 ≤ l) :
    (2*b+3)*l+1+(l*b+1) ≤ 12*(l*b)-12*l := by
  have t := Nat.mul_le_mul_left l hb
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm b l]
  omega

theorem power_path (w u : Word) (b j : Nat) (e : b = w.length+2)
    (r : Fin (d+1)) (h : r.val = j) (i : Nat) (s : i+j = d) :
    (program d).Path (meter r w u .scale b 0 (b^i) 0 0)
      (12*b^(d+1)-12*b^i) (scan d .mask w u 0 (b^(d+1)) 0) := by
  induction j generalizing i r with
  | zero =>
    have er : r = 0 := Fin.ext h
    have ei : i = d := s
    rw [er,ei]
    have p := scale_path (d:=d) 0 w u b (b^d) 0 0
    simp only [Fin.val_zero,if_true,boost,Nat.zero_add,← Nat.pow_succ] at p
    have z := scale_cost b (b^d) (by omega) (Nat.pow_pos (by omega))
    rw [← Nat.pow_succ,Nat.succ_eq_add_one] at z
    subst b
    exact p.mono (by omega)
  | succ j ih =>
    have p := scale_path r w u b (b^i) 0 0
    simp only [if_neg (show r.val ≠ 0 by omega),boost,Nat.zero_add,← Nat.pow_succ] at p
    have q := transfer_path r w u b 0 (b^(i+1)) 0
    rw [Nat.zero_add] at q
    have t := ih (prev r) (by simp only [prev]; omega) (i+1) (by omega)
    have z := scale_cost b (b^i) (by omega) (Nat.pow_pos (by omega))
    rw [← Nat.pow_succ,Nat.succ_eq_add_one] at z
    have l := Nat.pow_le_pow_right (show b > 0 by omega) (show i+1 ≤ d+1 by omega)
    exact ((p.trans q).trans t).mono (by omega)

theorem power_done (d : Nat) (w u : Word) :
    Done (meter (Fin.last d) w u .scale (w.length+2) 0 1 0 0)
      (15*(w.length+2)^(d+1)+3) (masks (d+1) w u) := by
  have p := power_path w u (w.length+2) d rfl (Fin.last d) rfl 0 (Nat.zero_add _)
  rw [Nat.pow_zero] at p
  exact (masks_done d w u).before p (by omega)

end ATL.Complexity.ATSOracleTape.Raw
