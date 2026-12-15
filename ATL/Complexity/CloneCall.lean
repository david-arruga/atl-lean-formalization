import ATL.Complexity.MenuClone

/-! Copy and erase have the same endpoints and exact duration.
Both guards belong to the candidate track. -/
namespace ATL.Complexity.CloneCall
open PairCell MenuCarry WidthPass DecisionLink TickPath MenuClone

variable (m : Bits) (s v : Tape 3) (lo top : Int)

def vacant : Tape 72 := tape m s (fun j => if lo < j ∧ j ≤ top then .blank else v j)

theorem call (erase : Bool) (le : lo ≤ top) (guard : s lo = guardCell) (stop : s (top+1) = stopCell)
    (bin : ∀ i, lo < i → i ≤ top → s i = zero ∨ s i = one)
    (same : ∀ i, lo < i → i ≤ top → s i = v i) :
    Call (machine erase) top (if erase then tape m s v else vacant m s v lo top)
      (2*(top-lo).toNat+2) true top (if erase then vacant m s v lo top else tape m s v) := by
  let z := stage erase m s v lo top lo
  have p := down erase m s v lo top (top-lo).toNat (by omega) bin
  rw [show lo+(↑(top-lo).toNat : Int) = top by omega] at p
  have a : Path (machine erase) ⟨0,lo,z⟩ 1 ⟨1,lo+1,z⟩ := by
    have e : (read (z lo)).2.1 = guardCell := (projection ..).trans guard
    apply InputCursor.unchanged (m := .right) rfl (show z lo = _ from rfl)
    simp [machine,e]
  have r : Path (machine erase) ⟨1,lo+1,z⟩ (top+1-(lo+1)).toNat ⟨1,top+1,z⟩ := by
    apply PairMotion.ascend _ _ (by omega) rfl
    intro k l u
    have e : (read (z k)).2.1 = s k := projection ..
    rcases bin k (by omega) (by omega) with g | g <;> simp [machine,e,g,stopCell,zero,one]
  have f : Path (machine erase) ⟨1,top+1,z⟩ 1 ⟨2,top,z⟩ := by
    have e : (read (z (top+1))).2.1 = stopCell := (projection ..).trans stop
    have g := InputCursor.unchanged (M := machine erase) (p := 1) (q := 2) (m := .left)
      rfl (show z (top+1) = _ from rfl) (by simp [machine,e])
    rw [show top+1+Motion.left.offset = top by simp [Motion.offset]; omega] at g
    exact g
  have h := join (join (join p a) r) f
  have start : stage erase m s v lo top top = if erase then tape m s v else vacant m s v lo top := by
    funext j
    cases erase <;> simp only [stage,vacant,tape,if_true,Bool.false_eq_true,if_false] <;> split
    all_goals first | rfl | (rename_i l; simp [Int.not_lt_of_ge l.2,same j l.1 l.2])
  have finish : z = if erase then vacant m s v lo top else tape m s v := by
    funext j
    cases erase <;> simp only [z,stage,vacant,tape,if_true,Bool.false_eq_true,if_false] <;> split
    all_goals first | rfl | (rename_i l; simp [l.1,same j l.1 l.2])
  rw [start,finish,show (top-lo).toNat+1+(top+1-(lo+1)).toNat+1 = 2*(top-lo).toNat+2 by omega] at h
  exact ⟨_,h,rfl⟩

end ATL.Complexity.CloneCall
