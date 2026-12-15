import ATL.Complexity.MenuStream
import ATL.Complexity.DecisionCycle

/-! The two guards are explicit resources. Left and right contexts
are arbitrary, and the head moves from the last delimiter to the stop. -/
namespace ATL.Complexity.MenuCall
open Encoding Block DecisionLink TapeView TapeSweep WidthControl MenuCarry MenuSweep MenuLayout

variable {k : Nat} {d : Menus k} {ds : Digits}

def pos (l : Strip) (d : Menus k) : Int := ((positive.seq k).bits d).length + (l.length : Int)

def frame (l : Strip) (ds : Digits) (r : Strip) : Tape 3 :=
  tape ((marks ds ++ guardCell :: l).reverse ++ stopCell :: r)

theorem start (l r : Strip) (h : Ready d ds) :
    prev (0 : C) (marks ds ++ guardCell :: l) (stopCell :: r) =
      ⟨carry.start,pos l d,frame l ds r⟩ := by
  have n : ((marks ds ++ guardCell :: l).length : Int) = pos l d + 1 := by
    rw [pos,List.length_append,List.length_cons,(bound h).2.2]; omega
  unfold frame
  cases e : marks ds ++ guardCell :: l with
  | nil => simp at e
  | cons x xs =>
    rw [e,List.length_cons] at n
    simp only [prev,view,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show (xs.length : Int) = pos l d by omega]
    rfl

theorem finish (l r : Strip) (h : Ready d ds) (p : C) :
    view p (marks ds ++ guardCell :: l) (stopCell :: r) =
      ⟨p,pos l d+1,frame l ds r⟩ := by
  unfold view frame pos
  rw [List.length_append,List.length_cons,(bound h).2.2]
  congr 1

theorem step (l r : Strip) (h : Ready d ds) :
    ∃ t ≤ 2*((positive.seq k).bits d).length+2,
      Call carry (pos l d) (frame l ds r) t (inc ds).isSome
        (pos l d+1) (frame l (result ds) r) := by
  obtain ⟨t,le,p⟩ := call ds l r
  have ready : Ready d (result ds) := (MenuOrdinal.stable ds).1.trans h
  rw [start l r h,finish l r ready] at p
  rw [(bound h).2.2] at le
  exact ⟨t,le,_,p,by cases inc ds <;> rfl⟩

end ATL.Complexity.MenuCall
