import ATL.Complexity.StackTravel

/-! A pointwise update of a contiguous truth vector. The first
separator is consumed but never overwritten. -/
namespace ATL.Complexity.StackMap
open Encoding RegionTape DecisionLink TickPath

def machine (f : Bool → Bool) : Machine 2 21 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x := match x with
    | .input b => ⟨0,.input (f b),.right⟩
    | _ => ⟨1,x,.right⟩

theorem commute (s : Tape 21) (xs : Strip) (i j : Int) (y : Cell) (h : i < j) :
    write (place s j xs) i y = place (write s i y) j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [place]
    rw [← ih (j+1) (by omega)]
    funext k
    simp only [RegionTape.write]
    split <;> split <;> first | rfl | omega

theorem update (f : Bool → Bool) (w : Word) (s : Tape 21) (i : Int) :
    Path (machine f) ⟨0,i,place s i (TapeView.raw 21 w)⟩ w.length
      ⟨0,i+w.length,place s i (TapeView.raw 21 (w.map f))⟩ := by
  induction w generalizing i s with
  | nil => simp [TapeView.raw,place]; exact .refl _
  | cons b w ih =>
    let v := place s (i+1) (TapeView.raw 21 w)
    have a := CellSweep.changeCell (M := machine f) (p := 0) (q := 0)
      (s := write v i (.input b)) (i := i) (x := .input b) (y := .input (f b))
      (m := .right) rfl (by simp [RegionTape.write]) rfl
    have e : write (write v i (.input b)) i (.input (f b)) = write v i (.input (f b)) := by
      funext k; by_cases e : k = i <;> simp [RegionTape.write,e]
    rw [e] at a
    unfold v at a
    rw [commute _ _ _ _ (.input (f b)) (by omega)] at a
    have z := join a (ih (write s i (.input (f b))) (i+1))
    rw [← commute _ _ _ _ (.input (f b)) (by omega)] at z
    rw [List.length_cons,Nat.add_comm w.length 1,
      show i+((1+w.length : Nat) : Int) = i+1+w.length by omega]
    exact z

theorem call (f : Bool → Bool) (w : Word) (s : Tape 21) (i : Int)
    (endAt : s (i+w.length) = sep) :
    Call (machine f) i (place s i (TapeView.raw 21 w)) (w.length+1) true
      (i+w.length+1) (place s i (TapeView.raw 21 (w.map f))) := by
  have e : place s i (TapeView.raw 21 (w.map f)) (i+w.length) = sep := by
    rw [outside _ _ _ _ (.inr (by simp [TapeView.raw])),endAt]
  have z := InputCursor.unchanged (M := machine f) (p := 0) (q := 1) (m := .right) rfl e rfl
  exact ⟨_,join (update f w s i) z,rfl⟩

end ATL.Complexity.StackMap
