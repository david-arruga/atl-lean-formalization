import ATL.Complexity.FrameQuery

/-! No counters or scattered marks in the local input. Both strips
have a guard and a stop around a window of the same width. -/
namespace ATL.Complexity.FrameLayout
open Encoding Block MenuCarry MenuLayout TapeView MaskRound WidthControl

def strip (l xs r : Strip) :=
  tape (l.reverse ++ guardCell :: (xs ++ stopCell :: r))

theorem erase (l xs r : Strip) :
    (fun j : Int => if (l.length : Int) < j ∧ j ≤ (l.length : Int)+xs.length then
      Symbol.blank else strip l xs r j) = strip l (List.replicate xs.length .blank) r := by
  let left := l.reverse ++ [guardCell]
  have len : left.length = l.length+1 := by simp [left]
  have eq (ys : Strip) : strip l ys r = tape (left ++ (ys ++ stopCell :: r)) := by
    simp [strip,left]
  funext j
  rw [eq,eq]
  simp only [tape]
  by_cases neg : j < 0
  · simp [neg]
  rw [if_neg neg,if_neg neg]
  by_cases a : j.toNat < left.length
  · rw [List.getElem?_append_left a,List.getElem?_append_left a,if_neg (by omega)]
  rw [List.getElem?_append_right (by omega : left.length ≤ j.toNat),
    List.getElem?_append_right (by omega : left.length ≤ j.toNat)]
  rw [List.getElem?_append,List.getElem?_append,List.length_replicate,List.getElem?_replicate]
  split <;> split <;> first | rfl | omega

variable {k : Nat} (d : Menus k) (l r : Strip)

def menus := (positive.seq k).bits d

theorem original : MenuCall.frame l (fresh d) r = strip l (raw 3 (menus d)) r := by
  simp [MenuCall.frame,(layout d).2.2,strip,menus]

def input (menu mask hits : Word) (l r z : Strip) :=
  PairCell.tape MaskStencil.clear
    (strip l (raw 3 menu) (raw 3 mask.reverse ++ .blank :: r))
    (strip l (List.replicate menu.length .blank) (raw 3 hits ++ .blank :: z))

theorem rawInput (z : Strip) (c : Fin k → Bool) (f : Nat → Bool) :
    FrameQuery.input d c f l r z = input (menus d) ((List.finRange k).map c)
      ((List.range (entries d)).map f) l r z := by
  unfold FrameQuery.input FrameQuery.empty CloneCall.vacant PaintBoard.base PaintBoard.top
    PaintBoard.wheel PaintBoard.data RowQuery.board
  dsimp only
  rw [original,original,WheelIndex.start]
  have e := erase l (raw 3 (menus d)) (raw 3 ((List.range (entries d)).map f) ++ .blank :: z)
  have size : (raw 3 (menus d)).length = (menus d).length := by simp [raw]
  rw [size] at e
  rw [show MenuCall.pos l d-width d = (l.length : Int) by unfold MenuCall.pos width; omega,
    show MenuCall.pos l d = (l.length : Int)+(menus d).length by unfold MenuCall.pos menus; omega,e]
  rfl

end ATL.Complexity.FrameLayout
