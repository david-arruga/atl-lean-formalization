import ATL.Complexity.SATQueryGroup

/-! Rewind from any input address, skipping the two auxiliary bits.
A forward step stays at the end blank and signals exhaustion. -/
namespace ATL.Complexity.SATQueryMotion
open Encoding SATPins SATTracks SATRoute SATCanvas SATQueryTape DecisionLink TickPath

def rewind : Machine 5 21 where
  start := 0
  answer q := if q == 4 then some true else none
  transition q z := match q.val with
    | 0 => ⟨1,z,.left⟩
    | 1 => if (BitTrack.read z).2 == .blank then ⟨2,z,.right⟩ else ⟨1,z,.left⟩
    | 2 => ⟨3,z,.right⟩
    | _ => ⟨4,z,.right⟩

def stepper : Machine 3 21 where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := if (BitTrack.read z).2 == .blank then ⟨2,z,.stay⟩ else ⟨1,z,.right⟩

def first := lift (onData rewind).2
def next := lift (onData stepper).2

variable (x : FormulaInput) (a : Ink) (p : Pins)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem back (i : Nat) (le : i ≤ B) :
    Path rewind ⟨1,(i : Int)-1,s⟩ (i+5) ⟨4,0,s⟩ := by
  induction i with
  | zero =>
    have u : Path rewind ⟨1,-1,s⟩ 1 ⟨1,-2,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by simp only [rewind,SATMarks.contents]; rfl)
    have v : Path rewind ⟨1,-2,s⟩ 1 ⟨1,-3,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by simp only [rewind,SATMarks.contents]; rfl)
    have w : Path rewind ⟨1,-3,s⟩ 1 ⟨2,-2,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl (by simp only [rewind,SATMarks.contents]; rfl)
    have y : Path rewind ⟨2,-2,s⟩ 1 ⟨3,-1,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl rfl
    have z : Path rewind ⟨3,-1,s⟩ 1 ⟨4,0,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl rfl
    have all := join u (join v (join w (join y z)))
    exact all
  | succ i ih =>
    have u : Path rewind ⟨1,i,s⟩ 1 ⟨1,(i : Int)-1,s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp only [rewind,SATMarks.unchanged,Machine.initialTape_get _ _ le]; rfl)
    rw [show ((i+1 : Nat) : Int)-1 = i by omega,show i+1+5 = 1+(i+5) by omega]
    exact join u (ih (by omega))

theorem reset (i : Nat) (le : i ≤ B) :
    Call first i (stack x a p) (i+6) true 0 (stack x a p) := by
  have b : Path rewind ⟨0,i,s⟩ 1 ⟨1,(i : Int)-1,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  rw [show i+6 = 1+(i+5) by omega]
  exact SATQueryTape.call x a (onData_call x p empty (M := rewind) ⟨4,join b (back x i le),rfl⟩)

theorem advance (i : Nat) (lt : i < B) :
    Call next i (stack x a p) 1 true (↑(i+1 : Nat)) (stack x a p) := by
  have h : Path stepper ⟨0,i,s⟩ 1 ⟨1,(i : Int)+1,s⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl
      (by simp [stepper,SATMarks.unchanged,Machine.initialTape_get _ i lt])
  rw [Int.natCast_add,Int.natCast_one]
  exact SATQueryTape.call x a (onData_call x p empty (M := stepper) ⟨1,h,rfl⟩)

theorem done : Call next B (stack x a p) 1 false B (stack x a p) := by
  have h : Path stepper ⟨0,B,s⟩ 1 ⟨2,B,s⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl
      (by simp [stepper,SATMarks.unchanged,Machine.initialTape_blank (encodeFormula x) B
        (.inr (by omega))])
  exact SATQueryTape.call x a (onData_call x p empty (M := stepper) ⟨2,h,rfl⟩)

end ATL.Complexity.SATQueryMotion
