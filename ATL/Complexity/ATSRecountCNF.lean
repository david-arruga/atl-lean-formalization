import ATL.Complexity.ATSRecountBinary

/-! MC-011. The implicit dimensions at the CNF to ATS boundary
can be evaluated independently of the shape pass in CNF.writer.
Allow both evaluations of volume and the extra clause count.
The linear part still fits the original bound because each output
block contributes two clauses beyond its literal count. -/
namespace ATL.Complexity.ATSRecount
open Encoding ATSClauses ATSOnWords
variable {m : Nat}

/-- Map clause lengths, then add them up. Reserve four units per
map step and four per sum step in addition to the length passes. -/
def occurrenceFee : CNF.Form m → Nat
  | [] => 6
  | c :: f => lengthFee c + 8 + occurrenceFee f

theorem occurrence_eq (f : CNF.Form m) :
    occurrenceFee f = 3*CNF.occurrences f + 10*f.length + 6 := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [occurrenceFee,length_eq,ih,CNF.occurrences,List.map_cons,List.sum_cons,
      List.length_cons]
    omega

variable (f : CNF.Form m)

/-- Computing variables and count separately uses three lengths
of the outer list, two occurrence counts, and fixed arithmetic. -/
def dimensionsFee := 3*lengthFee f + 2*occurrenceFee f + 12

theorem dimensions_eq :
    dimensionsFee f = 29*f.length + 6*CNF.occurrences f + 30 := by
  rw [dimensionsFee,length_eq,occurrence_eq]
  omega

def fromCNF : Emit.Tape := Emit.extra (dimensionsFee f) (CNF.toGame f)

theorem fromCNF_out : (fromCNF f).out = (CNF.toGame f).out := rfl

theorem fromCNF_correct : Represents (fromCNF f).out (CNF.Sat f) :=
  CNF.game_correct f

theorem fromCNF_cost : (fromCNF f).cost = (CNF.toGame f).cost + dimensionsFee f :=
  Nat.add_comm ..

theorem fromCNF_bound :
    (fromCNF f).cost ≤ 24*CNF.occurrences f + 59*f.length + 49 +
      65536*(CNF.variables f+CNF.count f+1)^3 := by
  have := CNF.game_bound f
  rw [fromCNF_cost,dimensions_eq]
  omega

theorem fromCNF_dimensions (b : Nat) (hv : CNF.variables f ≤ b) (hc : CNF.count f ≤ b) :
    (fromCNF f).cost ≤ 30*b+19 + 65536*(2*b+1)^3 := by
  have := (CNF.counts f).2
  apply Nat.le_trans (fromCNF_bound f)
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end ATL.Complexity.ATSRecount
