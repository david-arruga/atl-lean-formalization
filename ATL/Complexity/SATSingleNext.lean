import ATL.Complexity.SATSingleVote

/-! A concrete one-step test for any reachable row with one slot.
Generated continuations are included. Witness tests are separate. -/
namespace ATL.Complexity.SATSingleNext
open Encoding SATSingleVote SATSlotNode SATSlotScan SATLive SATChildView
open DecisionLink DecisionSeq TypeElimination Voting

def programs : Programs := fun _ _ => ⟨_,stop SATChildView.width true⟩
def machine := SATSlotScan.machine programs
def budget (b : Nat) := 2^(8*b+5)*(16800*(b+5)^7+1)

theorem ready (x : FormulaInput) (v p d : Word) : Ready x v p d programs both 0 := by
  intro u w _ _ g i _ sign
  exact ⟨0,Nat.le_refl _,stopped ..⟩

theorem call (x : FormulaInput) (v : Word) (pos : 0 < x.players)
    (reach : SATBankLoop.Reachable x v) (one : (slots x.tree).length = 1) :
    SATPairChecks.NextTest machine x v (budget (encodeFormula x).length) := by
  intro d p i cur
  obtain ⟨z,h,j,e⟩ := strongest x one
  obtain ⟨t,le,path⟩ := SATSlotScan.call x v p d programs both 0 pos reach i cur z
    (guards x z h) (ready x v p d)
  rw [SATLiveChecks.next,equivalent x z one h j e]
  have len : v.length ≤ 2^(4*(encodeFormula x).length) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  refine ⟨t,Nat.le_trans (Nat.le_trans le (SATChildClock.single _ _ _ len)) ?_,path⟩
  apply Nat.mul_le_mul_left
  simpa using Nat.add_le_add_right (SATSlotMatch.bound (encodeFormula x).length 0) 1

theorem clock (b : Nat) : budget b ≤ 2^(15*b+41) := by
  have sm : b+5 ≤ 2^(b+3) := by
    induction b with
    | zero => decide
    | succ b ih =>
      rw [show b+1+3 = b+3+1 by omega,Nat.pow_succ]
      omega
  have p := Nat.pow_le_pow_left sm 7
  rw [← Nat.pow_mul] at p
  rw [budget,show 15*b+41 = 8*b+5+(15+(b+3)*7) by omega,Nat.pow_add 2 (8*b+5),
    Nat.pow_add 2 15]
  apply Nat.mul_le_mul_left
  have := Nat.two_pow_pos ((b+3)*7)
  omega

end ATL.Complexity.SATSingleNext
