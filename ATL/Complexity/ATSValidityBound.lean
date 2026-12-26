import ATL.Complexity.ATSValidityRun

/-! MC-011. The local validation work is cubic in the binary
word length. Add the actual query construction allowance for
one SAT request per row. All bounds apply before validation. -/
namespace ATL.Complexity.ATSValidity
open Encoding Encoding.Guarded Encoding.Listed.Certificate ATSOracle
variable (x : Listed.Source) (svc : Service x)

theorem distinct_bound : (distinct x).cost ≤ 58*(size x+1)^3 := by
  have a : x.memberships ≤ size x := (Listed.Wire.fits x).memberships
  have b : x.menuEntries ≤ size x := (Listed.Wire.fits x).menus
  have c : x.states.val*x.players.val ≤ size x := (Listed.Wire.fits x).directory
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have small : 6*(x.memberships+x.menuEntries)+(9*x.players.val+26)*x.states.val ≤
      47*(size x+1) := by
    rw [Nat.add_mul (9*x.players.val),Nat.mul_assoc 9,Nat.mul_comm x.players.val]
    omega
  have big := Nat.mul_le_mul small (Nat.pow_le_pow_left (Nat.le_succ_of_le q) 2)
  have e : 47*(size x+1)*(size x).succ^2 = 47*(size x+1)^3 := by
    rw [Nat.succ_eq_add_one,Nat.pow_succ (size x+1) 2]
    ac_rfl
  rw [e] at big
  have d : size x+1 ≤ (size x+1)^3 := Nat.le_self_pow (by decide) _
  apply Nat.le_trans (distinct_charge x)
  omega

variable (B : Nat) (bound : ∀ c t s, (svc c t s).2 ≤ B)
include bound

theorem passing_bound (s : Location x) :
    (passing x (requests x svc) s).cost ≤ B + 8*size x + 14 := by
  have k : x.players.val ≤ size x := (Listed.Wire.fits x).players
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have b := bound (full x) (noneMask x) s
  simp only [passing,requests,events,Vector.getElem_ofFn,Fin.eta,copy_eq]
  omega

theorem inhabited_bound :
    (inhabited x svc).cost ≤ 37*(size x+1)^2+x.states.val*B := by
  have k : x.players.val ≤ size x := (Listed.Wire.fits x).players
  have q : x.states.val ≤ size x := (Listed.Wire.fits x).states
  have h := sum_constant (fun s => (passing x (requests x svc) s).cost)
    _ (passing_bound x svc B bound)
  have t := Nat.mul_le_mul_left (size x) q
  rw [Nat.add_mul _ 14,Nat.add_mul B,Nat.mul_comm B,Nat.mul_assoc 8] at h
  simp only [inhabited,every_cost]
  rw [Nat.pow_two,Nat.add_mul (size x) 1,Nat.mul_add (size x) (size x)]
  omega

theorem cost :
    (validate x svc).cost ≤ 100*(size x+1)^3+x.states.val*B := by
  have e := inhabited_bound x svc B bound
  have a := distinct_bound x
  have d : (size x+1)^2 ≤ (size x+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have t : size x+1 ≤ (size x+1)^3 := Nat.le_self_pow (by decide) _
  simp only [validate]
  omega

end ATL.Complexity.ATSValidity
