import ATL.Complexity.ATSPreWord
import ATL.Encoding.ListedCertBinary

/-! MC-011. The full binary listing pays for the rectangular
directory. This absorbs positional fetches from the certificate.
Charges hold even on invalid rows. The semantic statement requires
the promise of a valid one-step question, with no reducedness
premise and no requirement on duplicate proposals or memberships. -/
namespace ATL.Complexity.ATSPreWord
open Encoding Guarded Listed Listed.Certificate ATSOnWords
variable (x : Listed.Source) (s : Fin x.states.val)
    (c : Fin x.players.val → Bool) (u : Fin x.states.val → Bool)

theorem raw (w : Fin x.players.val → Nat) :
    (verify (x.rows s) c u w).cost ≤
      13*(ATSOracle.size x+1)*(x.states.val+1) := by
  let L := ATSOracle.size x
  have t := ATSQuery.row_budget x s
  change _ ≤ L at t
  have a := legal_cost (x.rows s) w
  have h := sum_constant (fun j => (safe (x.rows s) c u w j).cost) (12*L+6) (by
    intro j
    have := next_cost (x.rows s) c w j
    simp only [safe]
    omega)
  change _ ≤ 13*(L+1)*(x.states.val+1)
  simp only [verify,every_cost,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h ⊢
  omega

theorem certificate_bound (z : Word) :
    (check (x.rows s) c u z).cost ≤ 19*(ATSOracle.size x+1)^2+5*z.length := by
  let L := ATSOracle.size x
  have t := ATSQuery.row_budget x s
  change _ ≤ L at t
  have d : (x.players.val+1)*(x.states.val+1) ≤ L+1 := by
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have b := Nat.mul_le_mul_left (13*(L+1)) d
  rw [Nat.mul_assoc 13 (L+1) (L+1),← Nat.pow_two] at b
  have p := Listed.Certificate.parse_cost x.players.val z
  have l : L+1 ≤ (L+1)^2 := Nat.le_self_pow (by decide) _
  change _ ≤ 19*(L+1)^2+5*z.length
  dsimp only [check]
  split
  · dsimp only; omega
  · rename_i xs _
    have h := Nat.mul_le_mul_left (x.players.val+1) (raw x s c u (fetch xs))
    change _ ≤ (x.players.val+1)*(13*(L+1)*(x.states.val+1)) at h
    rw [Nat.mul_left_comm (x.players.val+1) (13*(L+1))] at h
    dsimp only; omega

def test (z : Word) : Bill Bool :=
  match x.formula with
  | .next m (.atom a) =>
    check (x.rows x.start) (fun i => m[i.val]) (fun i => (x.rows i).labels[a.val]) z
  | _ => ⟨false,1⟩

def certificate (w z : Word) : Bill Bool :=
  let v := ATSDecode.parse w
  let r := match v.out with
    | none => (⟨false,1⟩ : Bill Bool)
    | some y => test y z
  ⟨r.out,v.cost+r.cost+8⟩

theorem certificate_cost (w z : Word) :
    (certificate w z).cost ≤ 111*(w.length+1)^2+5*z.length := by
  have v := ATSDecode.parse_cost w
  have l : 1 ≤ (w.length+1)^2 := Nat.one_le_pow _ _ (by omega)
  dsimp only [certificate]
  split
  · dsimp only; omega
  · rename_i y e
    unfold test
    split
    · rename_i m a _
      have b := certificate_bound y y.start (fun i => m[i.val])
        (fun i => (y.rows i).labels[a.val]) z
      unfold ATSOracle.size at b
      rw [← (ATSDecode.parse_iff ..).mp e] at b
      omega
    · dsimp only; omega

end ATL.Complexity.ATSPreWord
