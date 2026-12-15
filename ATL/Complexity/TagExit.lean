import ATL.Complexity.TagEntry

/-! No numeric return address is supplied to the control. The first
fence to the right identifies the third bit of the selected atom. -/
namespace ATL.Complexity.TagExit
open Encoding AtomSite ProgramIndex RegionTape DecisionLink TickPath RowLookup

def machine : Machine 3 21 where
  start := 0
  answer p := if p == 2 then some true else none
  transition p x :=
    if p == 0 then
      if x = AtomRegister.fence then ⟨1,.input false,.left⟩ else ⟨0,x,.right⟩
    else ⟨2,x,.left⟩

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)

theorem restore (h : Here x j a) :
    write (store (fixed x j) ys) ((j : Int)+2) (.input false) = store (result x) ys := by
  have b := (tag x j a h).2
  rw [← b,show (j : Int)+2 = ((j+2 : Nat) : Int) by omega,ReturnMark.commute]
  unfold fixed
  rw [show (j : Int)+2 = ((j+2 : Nat) : Int) by omega]
  congr 1
  funext k
  simp only [RegionTape.write]; split <;> simp_all

theorem resume (h : Here x j a) (i : Nat) (le : i ≤ j) :
    Call machine i (store (fixed x j) ys) (j-i+4) true j (store (result x) ys) := by
  have cap := (span x j a h).1
  let v := store (fixed x j) ys
  have b := CellSweep.right (M := machine) (p := 0) (s := v) i (j-i+2) rfl (by
    intro k l u
    have ne := (freeData x k (by omega) (by omega)).1
    rw [show v k = result x k by
      unfold v; rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]]
    simp [machine,ne])
  rw [show (i : Int)+((j-i+2 : Nat) : Int) = j+2 by omega] at b
  have e : v ((j : Int)+2) = AtomRegister.fence := by
    unfold v; rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_pos rfl]
  have z := CellSweep.changeCell (M := machine) (p := 0) (q := 1) (m := .left)
    (y := .input false) rfl e rfl
  unfold v at z
  rw [restore x j a ys h,show (j : Int)+2+Motion.left.offset = j+1 by simp [Motion.offset]; omega] at z
  have y := InputCursor.unchanged (M := machine) (p := 1) (q := 2) (m := .left)
    rfl (show store (result x) ys ((j : Int)+1) = _ from rfl) rfl
  rw [show (j : Int)+1+Motion.left.offset = j by simp [Motion.offset]; omega] at y
  have g := join (join b z) y
  exact ⟨_,g,rfl⟩

end ATL.Complexity.TagExit
