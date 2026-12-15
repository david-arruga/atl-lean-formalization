import ATL.Complexity.FencedPrefix

/-! Enter from the marked tag. Its third bit becomes a fence. The
auxiliary header stays untouched during the rewind to the delimiter. -/
namespace ATL.Complexity.TagEntry
open Encoding AtomSite ProgramIndex RegionTape DecisionLink TickPath RowLookup

def machine : Machine 5 21 where
  start := 0
  answer p := if p == 4 then some true else none
  transition p x :=
    match p.val with
    | 0 => ⟨1,x,.right⟩
    | 1 => ⟨2,x,.right⟩
    | 2 => ⟨3,AtomRegister.fence,.left⟩
    | _ => if x = .blank then ⟨4,x,.stay⟩ else ⟨3,x,.left⟩

variable (x : GameInput) (j : Nat) (a : Fin x.atoms.val) (ys : Strip)

theorem clear : StackTravel.clear (fixed x j) := by
  intro i l
  rw [fixed,RegionTape.write,if_neg (by omega)]
  exact StackTravel.indexed _ _ l

theorem install :
    Path machine ⟨0,j,store (result x) ys⟩ 3 ⟨3,(j : Int)+1,store (fixed x j) ys⟩ := by
  let s := store (result x) ys
  have b := InputCursor.unchanged (M := machine) (p := 0) (q := 1) (m := .right)
    rfl (show s j = _ from rfl) rfl
  have c := InputCursor.unchanged (M := machine) (p := 1) (q := 2) (m := .right)
    rfl (show s ((j : Int)+1) = _ from rfl) rfl
  have d := CellSweep.changeCell (M := machine) (p := 2) (q := 3) (m := .left)
    (s := s) (i := (j : Int)+2) (y := AtomRegister.fence) rfl rfl rfl
  have eq : write s ((j : Int)+2) AtomRegister.fence = store (fixed x j) ys := by
    unfold s fixed
    rw [show (j : Int)+2 = ((j+2 : Nat) : Int) by omega,ReturnMark.commute]
  rw [eq,show (j : Int)+2+Motion.left.offset = j+1 by simp [Motion.offset]; omega] at d
  have z := join b c
  rw [show (j : Int)+1+Motion.right.offset = j+2 by simp [Motion.offset]; omega] at z
  exact join z d

theorem rewind (h : Here x j a) :
    Call machine j (store (result x) ys) (j+8) true (-3) (store (fixed x j) ys) := by
  have cap := (span x j a h).1
  let v := store (fixed x j) ys
  have b := CellSweep.left (M := machine) (p := 3) (s := v) (-3) (j+4) rfl (by
    intro k l u
    have ne := (ReturnMark.safe x k l (by omega)).1
    rw [show v k = result x k by
      unfold v; rw [keep _ _ _ (by omega),fixed,RegionTape.write,if_neg (by omega)]]
    change (if result x k = .blank then _ else _) = _
    rw [if_neg ne])
  rw [show (-3 : Int)+((j+4 : Nat) : Int) = j+1 by omega] at b
  have e : v (-3) = .blank := by
    unfold v; rw [keep _ _ _ (by omega),clear x j _ (by omega)]
  have z := InputCursor.unchanged (M := machine) (p := 3) (q := 4) (m := .stay) rfl e rfl
  rw [show j+8 = 3+(j+4)+1 by omega]
  exact ⟨_,join (join (install x j ys) b) z,rfl⟩

end ATL.Complexity.TagEntry
