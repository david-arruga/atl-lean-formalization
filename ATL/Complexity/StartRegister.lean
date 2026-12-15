import ATL.Complexity.ReadoutCut

/-! The start index now has exactly the two boundaries needed by the
same control that selects an atom inside a row. -/
namespace ATL.Complexity.StartRegister
open Encoding RegionTape ProgramIndex DecisionLink DecisionSeq ReadoutPrefix ReadoutCut AtomSite

variable (x : GameInput) (ys : Strip)
def left := pos x - 1
def base := write (cut x) (left x) AtomRegister.fence

theorem position : left x + 1 = pos x := by unfold left pos GameHeaders.consumed; omega

theorem room : left x < limit x := by have := position x; unfold limit; omega

theorem safe : StackTravel.clear (base x) := by
  intro i l
  rw [base,RegionTape.write,if_neg (by omega),cut,RegionTape.write,if_neg (by omega)]
  exact StackTravel.indexed _ _ l

abbrev set := follow CopyLabel.back (ReadoutCut.machine AtomRegister.fence)

theorem install :
    Call set (pos x) (store (cut x) ys) (1+(left x+4)) true (-3) (store (base x) ys) := by
  have move := InputCursor.unchanged (M := CopyLabel.back) (p := 0) (q := 1) (m := .left)
    rfl (show store (cut x) ys (pos x) = _ from rfl) rfl
  have e := position x
  rw [show (pos x : Int)+Motion.left.offset = left x by simp [Motion.offset]; omega] at move
  have a : Call CopyLabel.back (pos x) (store (cut x) ys) 1 true (left x) (store (cut x) ys) :=
    ⟨1,move,rfl⟩
  apply pass a
  apply rewind
  · intro i l
    rw [cut,RegionTape.write,if_neg (by omega)]
    exact StackTravel.indexed _ _ l
  · intro i l u
    have := room x
    have := cap x
    rw [cut,RegionTape.write,if_neg (by omega)]
    exact (ReturnMark.safe x i l (by omega)).1

theorem beginAt : store (base x) ys (left x) = AtomRegister.fence := by
  rw [keep _ _ _ (by omega),base,RegionTape.write,if_pos rfl]

theorem endAt :
    LabelControl.unpack (store (base x) ys ((left x : Int)+(codeword x.start).length+1)) = none := by
  have e := position x
  have := room x
  rw [size,show (left x : Int)+indexWidth x.states.val+1 = limit x by unfold limit; omega,
    keep _ _ _ (by omega),base,RegionTape.write,if_neg (by omega),cut,RegionTape.write,if_pos rfl]
  rfl

theorem digits (r : Nat) (l : r < (codeword x.start).length) :
    store (base x) ys ((left x : Int)+(codeword x.start).length-r) =
      .input (codeword x.start)[r]! := by
  let w := putIndex x.start []
  let t := w.length-1-r
  have len : w.length = indexWidth x.states.val := by simp [w,putIndex_length]
  have lt : t < w.length := by rw [size] at l; unfold t; omega
  have eq : (codeword x.start)[r]! = w[t] := by
    rw [getElem!_pos (codeword x.start) r l]
    exact List.getElem_reverse l
  have e := position x
  have l' : pos x+t < limit x := by unfold limit; omega
  rw [eq,size,show (left x : Int)+indexWidth x.states.val-r = ((pos x+t : Nat) : Int) by
    rw [size] at l; unfold t; omega]
  rw [keep _ _ _ (by omega),base,RegionTape.write,if_neg (by omega),cut,RegionTape.write,
    if_neg (by omega),dataAt x _ l']
  have z := (lengths x).1
  simp [word,List.getElem_append_right (show (headBits x).length ≤ pos x+t by omega),z,w]

end ATL.Complexity.StartRegister
