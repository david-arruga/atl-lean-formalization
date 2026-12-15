import ATL.Complexity.DistanceMove

/-! The two source markers are consumed. One output marker moves
from the table end by the exact distance between those markers. -/
namespace ATL.Complexity.DistanceLoop
open DecisionLink DecisionSeq FieldCell TickPath DistanceTape

abbrev machine := DecisionCycle.loop (stop 864 true) DistanceTape.machine

variable (tags : Int → Tag) (s : Tape 21) (h : Int) (N : Nat)

theorem run (r : Nat) (p k : Int) (start : h + (r : Int) + 1 = p) (le : p ≤ k)
    (lo : 0 ≤ h) (cap : k+r+1 ≤ N) :
    ∃ t ≤ (r+1)*(2*N+8), Call machine p (view tags s (pair h p) (some k)) t true h
      (view tags s DistanceMove.empty (some (k+r+1))) := by
  induction r generalizing p k with
  | zero =>
    have g := DistanceMove.call tags s p k h (by omega) le
    rw [if_pos (by omega : h = p-1),decide_eq_false (by omega : ¬ h < p-1),
      show p-1 = h by omega] at g
    rw [Int.natCast_zero,Int.add_zero]
    exact ⟨_,by omega,DecisionCycle.done (stopped ..) g⟩
  | succ r ih =>
    have g := DistanceMove.call tags s p k h (by omega) le
    rw [if_neg (by omega : h ≠ p-1),decide_eq_true (by omega : h < p-1)] at g
    obtain ⟨t,l,j⟩ := ih (p-1) (k+1) (by omega) (by omega) (by omega)
    rw [show k+(↑(r+1 : Nat) : Int)+1 = k+1+r+1 by omega]
    exact ⟨_,by rw [Nat.succ_mul (r+1) (2*N+8)]; omega,DecisionCycle.again (stopped ..) g j⟩

def seek : Machine 2 864 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x := if (read x).1.tag == .first then ⟨1,x,.stay⟩ else ⟨0,x,.right⟩

theorem reach (j : Int) (k : Int) (le : h ≤ j) (target : ∀ i, tags i = .first ↔ i = j) :
    let v := view tags s DistanceMove.empty (some k)
    Call seek h v ((j-h).toNat+1) true j v := by
  let v := view tags s DistanceMove.empty (some k)
  have p : Path seek ⟨0,h,v⟩ (j-h).toNat ⟨0,j,v⟩ := by
    apply FieldMotion.ascend _ _ le rfl
    intro i _ u
    have ne : tags i ≠ .first := fun e => by have := (target i).mp e; omega
    simp [seek,v,view,tape,unpack,ne]
  have z := InputCursor.unchanged (M := seek) (p := 0) (q := 1) (m := .stay) rfl
    (show v j = _ from rfl) (by simp [seek,v,view,tape,unpack,(target j).mpr rfl])
  rw [show j+Motion.stay.offset = j by simp [Motion.offset]] at z
  exact ⟨_,join p z,rfl⟩

end ATL.Complexity.DistanceLoop
