import ATL.Complexity.DistanceTape

/-! A two-tick marker shift between two measured scans. -/
namespace ATL.Complexity.DistanceMove
open DecisionLink FieldCell TickPath DistanceTape

variable (tags : Int → Tag) (s : Tape 21) (a : Int → Option Bool) (p k : Int)

theorem shift :
    Path machine ⟨2,k,view tags s a (some k)⟩ 2 ⟨4,k,view tags s a (some (k+1))⟩ := by
  have x : Path machine ⟨2,k,view tags s a (some k)⟩ 1 ⟨3,k+1,view tags s a none⟩ := by
    apply FieldLift.write (m := .right) rfl
    · simp +decide [machine,view,tape,unpack,ink]
    · intro j ne
      simp [view,tape,Ne.symm ne]
  have y : Path machine ⟨3,k+1,view tags s a none⟩ 1 ⟨4,k,view tags s a (some (k+1))⟩ := by
    have q : machine.transition 3 (view tags s a none (k+1)) =
        ⟨4,view tags s a (some (k+1)) (k+1),.left⟩ := by
      simp +decide [machine,view,tape,unpack,ink,show (3 : Fin 8).val = 3 from rfl]
    have z := FieldLift.write rfl q (by intro j ne; simp [view,tape,Ne.symm ne])
    rw [show k+1+Motion.left.offset = k by simp [Motion.offset]; omega] at z
    exact z
  exact join x y

theorem travel (le : p ≤ k) (clear : ∀ j, p ≤ j → a j = none) :
    Path machine ⟨2,p,view tags s a (some k)⟩ ((k-p).toNat+2+(k-(p-1)).toNat)
      ⟨4,p-1,view tags s a (some (k+1))⟩ := by
  have f : Path machine ⟨2,p,view tags s a (some k)⟩ (k-p).toNat
      ⟨2,k,view tags s a (some k)⟩ := by
    apply FieldMotion.ascend _ _ le rfl
    intro j _ hi
    simp +decide [machine,view,tape,unpack,show k ≠ j by omega]
  have g : Path machine ⟨4,k,view tags s a (some (k+1))⟩ (k-(p-1)).toNat
      ⟨4,p-1,view tags s a (some (k+1))⟩ := by
    apply FieldMotion.descend _ _ (by omega) rfl
    intro j lo _
    simp +decide [machine,view,tape,unpack,clear j (by omega),show (4 : Fin 8).val = 4 from rfl]
  exact join (join f (shift tags s a k)) g

def empty : Int → Option Bool := fun _ => none

theorem call (h : Int) (lo : h < p) (le : p ≤ k) :
    Call machine p (view tags s (pair h p) (some k)) (2*(k-p).toNat+6) (decide (h < p-1))
      (p-1) (view tags s (if h = p-1 then empty else pair h (p-1)) (some (k+1))) := by
  let f := if h = p-1 then fixed h else pair h (p-1)
  have z := DistanceTape.move tags s h p k lo
  have g := travel tags s f p k le (by
    intro j l
    unfold f
    split <;> simp [fixed,pair,show j ≠ p-1 by omega,show j ≠ h by omega])
  have t := join z g
  rw [show 2*(k-p).toNat+6 = 2+((k-p).toNat+2+(k-(p-1)).toNat)+1 by omega]
  by_cases e : h = p-1
  · rw [if_pos e,decide_eq_false (by omega : ¬ h < p-1)]
    have cmd : machine.transition 4 (view tags s f (some (k+1)) (p-1)) =
        ⟨7,view tags s empty (some (k+1)) (p-1),.stay⟩ := by
      simp +decide [machine,f,e,view,tape,unpack,fixed,StrideControl.save,empty,
        show (4 : Fin 8).val = 4 from rfl]
    have q := FieldLift.write rfl cmd (by intro j ne; simp [f,e,fixed,empty,view,tape,ne])
    exact ⟨7,join t (by simpa only [Motion.offset,Int.add_zero] using q),rfl⟩
  · rw [if_neg e,decide_eq_true (by omega : h < p-1)]
    have cmd : machine.transition 4 (view tags s f (some (k+1)) (p-1)) =
        ⟨6,view tags s (pair h (p-1)) (some (k+1)) (p-1),.stay⟩ := by
      simp +decide [machine,f,e,view,tape,unpack,pair,show (4 : Fin 8).val = 4 from rfl]
    have q := FieldLift.write rfl cmd (by intro j ne; simp [f,e])
    exact ⟨6,join t (by simpa only [Motion.offset,Int.add_zero] using q),rfl⟩

end ATL.Complexity.DistanceMove
