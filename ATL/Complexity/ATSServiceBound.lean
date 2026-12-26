import ATL.Complexity.ATSService

/-! Exact bit length of each actual query and a common bound for
the complete deterministic adapter. The tighter bound retains the
index width. A simple quadratic envelope is useful for composition. -/
namespace ATL.Complexity.ATSService
open Encoding ATSClauses ATSOracle
variable (x : Source) (c : Team x) (t : Region x) (s : Location x)

def bitCap (N : Nat) := (2*N+1)*(6*indexWidth (2*N+1)+7)+1
def charge (N : Nat) := (2*N+1)*(48*indexWidth (2*N+1)+40)+128*N+52

theorem request_length :
    (request x c t s).out.length =
      CNF.count (form x c t s) * (6*indexWidth (CNF.variables (form x c t s))+7)+1 := by
  rw [request_word,Binary.printed_bits]

theorem request_cost :
    let f := form x c t s
    (request x c t s).cost =
      CNF.count f * (48*indexWidth (CNF.variables f)+40)+3 +
      (18*CNF.occurrences f+30*f.length+17) +
      (ATSQuery.write (x.rows s) (fun a => c[a.val]) (fun i => t[i.val])).cost +
      overhead (x.rows s) f := by
  simp only [request,Binary.write_cost,CNF.writer_cost,ATSQuery.write_out,form]

theorem limits :
    let f := form x c t s
    f.length ≤ size x ∧ CNF.occurrences f ≤ size x ∧
    indexWidth (CNF.variables f) ≤ indexWidth (2*size x+1) ∧ CNF.count f ≤ 2*size x+1 := by
  obtain ⟨_,l,o,m,n⟩ :=
    ATSQuery.dimensions x s (fun a => c[a.val]) (fun i => t[i.val])
  exact ⟨l,o,(indexWidth_le_iff ..).mpr
    ⟨indexWidth_pos _,Nat.le_trans m (indexWidth_fits _)⟩,n⟩

theorem length_bound : (request x c t s).out.length ≤ bitCap (size x) := by
  obtain ⟨_,_,u,v⟩ := limits x c t s
  rw [request_length,bitCap]
  exact Nat.add_le_add_right
    (Nat.mul_le_mul v (Nat.add_le_add_right (Nat.mul_le_mul_left _ u) _)) _

theorem charge_bound : (request x c t s).cost ≤ charge (size x) := by
  obtain ⟨l,o,m,n⟩ := limits x c t s
  have g := Nat.mul_le_mul n (Nat.add_le_add_right (Nat.mul_le_mul_left 48 m) 40)
  have f := ATSQuery.write_bound x s (fun a => c[a.val]) (fun i => t[i.val])
  have k := (Listed.Wire.fits x).players
  have d := Nat.le_trans (x.local_choices s) (Listed.Wire.fits x).menus
  rw [request_cost]
  dsimp only [charge,overhead]
  unfold size at *
  omega

theorem quadratic (N : Nat) : charge N ≤ 320*(N+1)^2 := by
  have w : 48*indexWidth (2*N+1)+40 ≤ 96*(N+1) := by
    unfold indexWidth
    have := Nat.log2_le_self (2*N+1-1)
    omega
  have g := Nat.mul_le_mul (show 2*N+1 ≤ 2*(N+1) by omega) w
  have e : 2*(N+1)*(96*(N+1)) = (2*96)*(N+1)^2 := by rw [Nat.pow_two]; ac_rfl
  rw [e] at g
  have h : N+1 ≤ (N+1)^2 := Nat.le_self_pow (by decide) _
  unfold charge
  omega

theorem service_bound (oracle : Oracle) (x : Source) (c : Team x) (t : Region x)
    (s : Location x) : (service oracle x c t s).2 ≤ 320*(size x+1)^2 :=
  Nat.le_trans (charge_bound x c t s) (quadratic _)

end ATL.Complexity.ATSService
