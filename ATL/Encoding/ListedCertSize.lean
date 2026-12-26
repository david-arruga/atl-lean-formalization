import ATL.Encoding.ListedCertBinary

/-! MC-011. On reduced listings the witness fits in the source
set measure. The typed verifier takes at most cubic indexed work
on words of that length, including malformed ones. The validity
promise and the source encoding remain explicit. -/
namespace ATL.Encoding.Listed.Certificate
open Guarded
variable (x : Source) (ok : x.Valid) (red : Sets.Reduced x) (s : Fin x.states.val)
    (mask : Fin x.players.val → Bool) (target : Fin x.states.val → Bool)

include red in
theorem weight_bound : (x.rows s).weight ≤ Sets.size x := by
  rw [Sets.size,Sets.count_eq x red]
  exact Nat.le_trans (x.local_weight s) (Nat.le_add_left ..)

include red in
theorem small :
    (x.system ok).toModel.cpre (fun a => mask a = true) (fun t => target t = true) s ↔
      ∃ z : Word, z.length ≤ Sets.size x ∧ (check (x.rows s) mask target z).out = true := by
  rw [binary]
  constructor
  · rintro ⟨z,l,h⟩
    exact ⟨z,Nat.le_trans l (weight_bound x red s),h⟩
  · rintro ⟨z,_,e⟩
    exact ⟨z,Nat.le_trans (short _ _ _ _ e) ((x.rows s).choices_le (ok s)),e⟩

include ok red in
theorem cubic (z : Word) (l : z.length ≤ Sets.size x) :
    (check (x.rows s) mask target z).cost ≤ 48*(Sets.size x+1)^3 := by
  let d := Sets.size x
  have a : (x.rows s).weight ≤ d := weight_bound x red s
  have b : x.players.val ≤ d := Nat.le_trans (FromATS.players_le _)
    (Nat.le_trans ((x.rows s).choices_le (ok s)) a)
  have c : x.states.val ≤ d := Nat.le_add_right ..
  have r := check_cost (x.rows s) mask target z (ok s)
  have g : (18*(x.rows s).weight+13)*x.states.val ≤ (18*d+13)*d :=
    Nat.mul_le_mul (by omega) c
  have t : (18*(x.rows s).weight+13)*x.states.val+13*(x.rows s).weight+7 ≤
      32*(d+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at g ⊢
    omega
  have v := Nat.mul_le_mul (Nat.succ_le_succ b) t
  rw [Nat.mul_left_comm (d+1) 32,← Nat.pow_succ'] at v
  change (x.players.val+1)*((18*(x.rows s).weight+13)*x.states.val+13*(x.rows s).weight+7) ≤ 32*(d+1)^3 at v
  have f : d+1 ≤ (d+1)^3 := Nat.le_self_pow (by decide) _
  apply Nat.le_trans r
  change _ ≤ 48*(d+1)^3
  have sz : z.length ≤ d := l
  omega

end ATL.Encoding.Listed.Certificate
