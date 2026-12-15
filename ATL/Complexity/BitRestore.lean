import ATL.Complexity.BitTable
import ATL.Complexity.DecisionSeq

/-! Restore visited bits after exhaustion. The two guards stay
in place and the final head is at the unread suffix. -/
namespace ATL.Complexity.BitRestore
open Encoding Block TickPath TapeView TapeSweep WidthControl WidthReturn MenuCarry MenuSweep
open MenuCall MenuLayout BitSlot BitTable

def clean : Machine 2 3 where
  start := 0
  answer p := if p == 0 then none else some true
  transition _ x :=
    match x with
    | .work a => ⟨0,if a == 2 then stopCell else .input (a == 1),.right⟩
    | _ => ⟨1,x,.stay⟩

theorem path (l : Strip) (u r : Word) :
    Path clean (view 0 l (stopCell :: (u.map seen ++ suffixCells r))) (1+u.length+1)
      (view 1 (u.reverse.map Symbol.input ++ stopCell :: l) (suffixCells r)) := by
  have p := forward u seen Symbol.input (stopCell :: l) (suffixCells r)
    (M := clean) (p := 0) rfl (by intro b; cases b <;> rfl)
  have a : Path clean (view 0 l (stopCell :: (u.map seen ++ suffixCells r))) (1+u.length)
      (view 0 (u.reverse.map Symbol.input ++ stopCell :: l) (suffixCells r)) :=
    join (right _ _ rfl rfl) p
  refine join a ?_
  cases r <;> exact stay _ _ rfl rfl

variable {k : Nat}

theorem restore (d : Menus k) (l : Strip) (u r : Word) :
    DecisionLink.Call clean (pos l d+1) (frame l (fresh d) (window (u ++ r) r))
      (1+u.length+1) true (pos l d+2+u.length)
      (frame l (fresh d) (suffixCells (u ++ r))) := by
  have a := path (marks (fresh d) ++ guardCell :: l) u r
  have len : ((marks (fresh d) ++ guardCell :: l).length : Int) = pos l d + 1 := by
    rw [pos,List.length_append,List.length_cons,(bound (d := d) (ds := fresh d) (layout d).1).2.2]
    omega
  rw [split_window]
  simp only [view,List.length_append,List.length_map,List.length_reverse,List.length_cons,
    List.reverse_append,List.reverse_cons,List.map_reverse,List.reverse_reverse,List.append_assoc,
    List.singleton_append] at a
  simp only [List.length_append,List.length_cons] at len
  rw [len,show ((u.length + ((marks (fresh d)).length + (l.length+1)+1) : Nat) : Int) =
    pos l d+2+u.length by omega] at a
  refine ⟨1,?_,rfl⟩
  simpa only [show clean.start = 0 from rfl,frame,suffixCells,raw,List.map_append,List.append_assoc,List.reverse_append,
    List.reverse_cons,List.nil_append,List.cons_append] using a

end ATL.Complexity.BitRestore
