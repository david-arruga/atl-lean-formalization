import ATL.Complexity.MenuSearch
import ATL.Complexity.GuardedTable

/-! A reader ending at the table can insert the stop, then recover
the temporary zero pair and install the guard without decoding again. -/
namespace ATL.Complexity.FrameEntry
open Encoding Block TapeView WidthControl WidthPass WidthReturn DecisionLink DecisionSeq
open MenuCarry MenuSweep MenuLayout MenuCall TapeInsert TapeSplice MenuPadding

variable {k : Nat}
def bits (d : Menus k) := (positive.seq k).bits d
def front (u : Word) (d : Menus k) := extend u ++ bits d
def context (u : Word) : Strip := zero :: (raw 3 u).reverse
def before (u : Word) (d : Menus k) := (raw 3 (front u d)).reverse
def after (u : Word) (d : Menus k) := (raw 3 (bits d)).reverse ++ guardCell :: context u
def prepared (u : Word) (d : Menus k) (w : Word) :=
  frame (context u) (fresh d) (suffixCells w)

theorem left (u : Word) (d : Menus k) :
    before u d = (raw 3 (bits d)).reverse ++ zero :: zero :: (raw 3 u).reverse := by
  simp [before,front,extend,raw,zero]

theorem layout (u : Word) (d : Menus k) (w : Word) :
    marked (after u d) 2 w = prepared u d w := by
  unfold prepared frame
  rw [(MenuLayout.layout d).2.2,suffixCells,← List.cons_append,← List.append_assoc,pad]
  rfl

theorem lengths (u : Word) (d : Menus k) :
    (before u d).length = (front u d).length ∧
    ((after u d).length : Int) = pos (context u) d + 1 := by
  simp [before,after,pos,bits,raw,Int.add_assoc]

abbrev build := follow (insertTM 2) MenuSearch.search

theorem enter (u : Word) (d : Menus k) (w : Word) :
    Call build (front u d).length (Machine.initialTape (front u d ++ w))
      (2*w.length+2+(2*(bits d).length+5)) true (pos (context u) d+1) (prepared u d w) := by
  have a := TapeSplice.insert (before u d) 2 w
  rw [(lengths u d).1,show plainTape (before u d) w = _ from original (front u d) w] at a
  have b := MenuSearch.path d (raw 3 u).reverse (raw 3 w)
  dsimp only at b
  rw [show (raw 3 ((positive.seq k).bits d)).reverse ++ zero :: zero :: (raw 3 u).reverse = before u d from (left u d).symm] at b
  rw [← (lengths u d).2,← layout]
  apply pass a
  rw [← (lengths u d).1]
  exact ⟨5,b,rfl⟩

end ATL.Complexity.FrameEntry
