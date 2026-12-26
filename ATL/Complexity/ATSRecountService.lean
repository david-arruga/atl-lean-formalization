import ATL.Complexity.ATSRecountCNF
import ATL.Complexity.ATSServiceTrace

/-! Conservative extra allowances for the reverse adapter.
ATSService.overhead already prices dimension computation.
Even adding the full independent CNF recount and two more passes
to form the number of row variables preserves the original
quadratic and fifth-degree bounds. These are additional indexed
charges on the same calls, with no change to the oracle or log. -/
namespace ATL.Complexity.ATSRecount
open Encoding ATSOracle

variable (x : Source) (c : Team x) (t : Region x) (s : Location x)

/-- A further count of row variables allows enumeration of players,
menu lookups and sums, scanning each menu for its length, and the
arithmetic for the initial block of blocking bits. -/
def menuFee (x : Source) (s : Location x) :=
  16*x.players.val + 8*Listed.choices (x.rows s).menus + 8

def surcharge :=
  dimensionsFee (ATSService.form x c t s) + 2*menuFee x s

theorem surcharge_bound : surcharge x c t s ≤ 83*size x+46 := by
  obtain ⟨l,o,_,_⟩ := ATSService.limits x c t s
  have k := (Listed.Wire.fits x).players
  have d := Nat.le_trans (x.local_choices s) (Listed.Wire.fits x).menus
  rw [surcharge,dimensions_eq,menuFee]
  unfold size at *
  omega

theorem reserve (N : Nat) :
    ATSService.charge N + (83*N+46) ≤ 320*(N+1)^2 := by
  have w : 48*indexWidth (2*N+1)+40 ≤ 96*(N+1) := by
    unfold indexWidth
    have := Nat.log2_le_self (2*N+1-1)
    omega
  have g := Nat.mul_le_mul (show 2*N+1 ≤ 2*(N+1) by omega) w
  have e : 2*(N+1)*(96*(N+1)) = (2*96)*(N+1)^2 := by rw [Nat.pow_two]; ac_rfl
  rw [e] at g
  have h : 2*N+1 ≤ (N+1)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add N,Nat.one_mul,Nat.mul_one]
    omega
  unfold ATSService.charge
  omega

theorem request_bound :
    (ATSService.request x c t s).cost + surcharge x c t s ≤ 320*(size x+1)^2 :=
  Nat.le_trans (Nat.add_le_add (ATSService.charge_bound x c t s) (surcharge_bound x c t s))
    (reserve _)

theorem request_dimensions :
    (ATSService.request x c t s).cost + dimensionsFee (ATSService.form x c t s) ≤
      320*(size x+1)^2 := by
  have h := request_bound x c t s
  unfold surcharge at h
  omega

variable (oracle : ATSService.Oracle)

def extraTotal := ((ATSService.history oracle x).map fun e =>
  surcharge x e.coalition e.target e.state).sum

theorem extra_bound : extraTotal x oracle ≤ (size x)^3 * (83*size x + 46) := by
  have h : extraTotal x oracle ≤ (ATSService.history oracle x).length * (83*size x+46) := by
    unfold extraTotal
    generalize ATSService.history oracle x = es
    induction es with
    | nil => simp
    | cons e es ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (surcharge_bound ..)
  apply Nat.le_trans h
  have := ATSService.count_bound oracle x
  rw [ATSService.queries,List.length_map] at this
  exact Nat.mul_le_mul_right _ this

theorem service_total :
    total x (ATSService.service oracle x) + extraTotal x oracle ≤ 384*(size x+1)^5 := by
  have h := ATSService.fine_bound oracle x
  have b := extra_bound x oracle
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ (size x)) 3)
    (reserve (size x))
  rw [Nat.mul_left_comm _ 320,← Nat.pow_add,Nat.mul_add] at e
  change _ ≤ 320*(size x+1)^5 at e
  have d : (size x+1)^4 ≤ (size x+1)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  omega

end ATL.Complexity.ATSRecount
