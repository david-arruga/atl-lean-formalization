import ATL.Complexity.GapIndex
import ATL.Complexity.TapeSplice

/-! A concrete hidden interval with five data values. Two ordinary
bits and all three existing work symbols have distinct hidden codes. -/
namespace ATL.Complexity.FieldGap
open Encoding Block TapeView GapTape GameHeaders

abbrev D := Fin 5
abbrev Cell := Symbol 8
abbrev Strip := Cells 8

def showCell (x : D) : Cell :=
  match x.val with
  | 0 => .input false
  | 1 => .input true
  | 2 => .work 0
  | 3 => .work 1
  | _ => .work 2

def hide (x : D) : Cell := hidden 3 x
def seen (b : Bool) : D := if b then 3 else 2
abbrev stop : D := 4

def gap (u : Word) (xs : List D) : Gap 5 :=
  ⟨u.length,xs.length,fun j => xs[(j-u.length).toNat]?.getD 0⟩

theorem expanded (u w : Word) (xs : List D) :
    expand (gap u xs) (Machine.initialTape (a := 3) (u ++ w)) =
      tape (raw 8 u ++ (xs.map hide ++ raw 8 w)) := by
  funext j
  unfold expand gap Machine.initialTape tape raw
  dsimp only
  by_cases neg : j < 0
  · rw [if_pos (show j < u.length by omega),if_pos neg,if_pos neg]; rfl
  rw [if_neg neg,if_neg neg]
  by_cases lt : j < u.length
  · rw [if_pos lt,List.getElem?_append_left (by omega),
      List.getElem?_append_left (by simp; omega),List.getElem?_map]
    cases u[j.toNat]? <;> rfl
  rw [if_neg lt]
  conv => rhs; rw [List.getElem?_append_right (by simp; omega),List.length_map]
  by_cases mid : j < (u.length : Int)+xs.length
  · rw [if_pos mid,List.getElem?_append_left (by simp; omega),List.getElem?_map,
      show (j-u.length).toNat = j.toNat-u.length by omega,
      List.getElem?_eq_getElem (show j.toNat-u.length < xs.length by omega)]
    rfl
  rw [if_neg mid,if_neg (by omega),List.getElem?_append_right (by omega),
    List.getElem?_append_right (by simp; omega),List.length_map,List.getElem?_map,
    show (j-xs.length).toNat-u.length = j.toNat-u.length-xs.length by omega]
  cases w[j.toNat-u.length-xs.length]? <;> rfl

def headers (k p q : Positive) := bits k p q []

theorem split (k p q : Positive) (w : Word) : bits k p q w = headers k p q ++ w := by
  simp [headers,GameHeaders.bits]

theorem size (k p q : Positive) : (headers k p q).length = consumed k p q := by
  simp [headers,GameHeaders.length]

end ATL.Complexity.FieldGap
