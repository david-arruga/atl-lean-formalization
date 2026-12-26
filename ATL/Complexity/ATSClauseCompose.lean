import ATL.Complexity.ATSClauseClock
import ATL.Complexity.ATSClauseCNFWriter

/-! Indexed composition without encoding the intermediate clauses
twice. The output is a valid pointed ATS word. All truth claims
refer to the original CNF, including empty inputs and empty rows. -/
namespace ATL.Complexity.ATSClauses.CNF
open ATSOnWords
variable {m : Nat} (f : Form m)

def toGame : Emit.Tape :=
  let v := writer f
  Emit.extra (v.cost+2) (Emit.write v.out)

theorem game_correct : Represents (toGame f).out (Sat f) :=
  (Binary.target (writer f).out).iff (writer_correct f)

theorem game_bound :
    (toGame f).cost ≤ 18*occurrences f + 30*f.length + 19 +
      65536*(variables f+count f+1)^3 := by
  have := Emit.write_bound (writer f).out
  dsimp only [toGame,Emit.extra]
  rw [writer_cost]
  omega

theorem game_from_dimensions (b : Nat) (hv : variables f ≤ b) (hc : count f ≤ b) :
    (toGame f).cost ≤ 48*b+19 + 65536*(2*b+1)^3 := by
  obtain ⟨_,l⟩ := counts f
  apply Nat.le_trans (game_bound f)
  exact Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

end ATL.Complexity.ATSClauses.CNF
