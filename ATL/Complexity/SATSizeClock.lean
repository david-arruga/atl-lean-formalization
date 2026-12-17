import ATL.Complexity.SATSizeNext

/-! Explicit transition accounting from a clean pair of rows.
Only the restoring visitor cost is left as a variable. -/
namespace ATL.Complexity.SATSizeClock
open Encoding SATRegisterClock

theorem argument (n : Nat) : SATSizeArgument.clock n ≤ 34030*(n+5)^10 := by
  have p : SATSizeLoop.price n ≤ 34020*(n+5)^9 := by
    have := locate n
    have := grow n 9 (by decide)
    unfold SATSizeLoop.price SATSizeProbe.cost
    omega
  have h := scale _ _ _ _ p
  simp only [Nat.reduceAdd] at h
  have := grow n 10 (by decide)
  unfold SATSizeArgument.clock; omega

theorem setup (n : Nat) :
    SATSizePrepare.cost n + SATSizePrepare.release n ≤ 68100*(n+5)^10 := by
  have := argument n
  have := grow n 10 (by decide)
  unfold SATSizePrepare.cost SATSizePrepare.release
  omega

def budget (n c : Nat) := 68300*(n+5)^10 + 2^(2*n)*(c+4*n+7)

theorem bound {u : Word} {x : FormulaInput} (ok : SATInput.parse u = some x) (c : Nat) :
    SATSizeNext.clock x c ≤ budget u.length c := by
  have h := SATProfileClock.total ok c
  have eq := ((SATInput.parse_iff ..).mp ok).1
  have := setup u.length
  have := Nat.pow_le_pow_right (n := u.length+5) (by omega) (by decide : 3 ≤ 10)
  unfold SATSizeNext.clock budget
  simp only [← eq]
  omega

end ATL.Complexity.SATSizeClock
