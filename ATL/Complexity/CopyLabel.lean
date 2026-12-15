import ATL.Complexity.StackPush

/-! Copy an unmarked data bit to the left of the current stack.
No argument to the machine supplies the value of the bit. -/
namespace ATL.Complexity.CopyLabel
open Encoding StackTravel RegionTape StackTrip ProgramIndex DecisionLink DecisionSeq

def back : Machine 2 21 where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ x := ⟨1,x,.left⟩

abbrev branch (b : Bool) := follow back (follow leave
  (follow (StackPush.machine (.input b)) (restoreCell (.input b))))
abbrev machine := BitDispatch.branch (branch false) (branch true)

variable (s : Tape 21) (j : Nat) (xs : Strip) (b : Bool)

theorem fromBit (safe : Safe s j) (e : s j = .input b)
    (dense : Symbol.blank ∉ xs) :
    Call (branch b) ((j : Int)+1) (store s xs) (2*xs.length+2*j+12)
      true j (store s (.input b :: xs)) := by
  have move := InputCursor.unchanged (M := back) (p := 0) (q := 1) (m := .left)
    rfl (show store s xs ((j : Int)+1) = _ from rfl) rfl
  rw [show (j : Int)+1+Motion.left.offset = j by simp [Motion.offset]; omega] at move
  have h : Call back ((j : Int)+1) (store s xs) 1 true j (store s xs) :=
    ⟨1,move,rfl⟩
  have z := StackPush.call _ xs (.input b) (blank s j safe.base) dense
  have r := arrive s j (.input b :: xs) (.input b) safe e
  rw [show 2*xs.length+2*j+12 = 1+(j+4+(2*xs.length+3+(j+4))) by omega]
  exact pass h (pass (depart s j xs safe) (pass z r))

theorem framed (safe : Safe s j) (e : s j = .input b)
    (dense : Symbol.blank ∉ xs) :
    Call machine j (store s xs) (2*xs.length+2*j+13)
      true j (store s (.input b :: xs)) := by
  have hit : store s xs j = .input b := (keep _ _ _ (by omega)).trans e
  have p := fromBit s j xs b safe e dense
  rw [show 2*xs.length+2*j+13 = 1+(2*xs.length+2*j+12) by omega]
  cases b
  · exact BitDispatch.zero _ hit p
  · exact BitDispatch.one _ hit p

variable (x : GameInput) (j : Nat) (xs : Strip) (b : Bool)

theorem selected (lt : j < (encodeGame x).length) (e : result x j = .input b)
    (dense : Symbol.blank ∉ xs) :
    Call (branch b) ((j : Int)+1) (store (result x) xs) (2*xs.length+2*j+12)
      true j (store (result x) (.input b :: xs)) :=
  fromBit (result x) j xs b (safePrefix x j lt) e dense

theorem copy (lt : j < (encodeGame x).length) (e : result x j = .input b)
    (dense : Symbol.blank ∉ xs) :
    Call machine j (store (result x) xs) (2*xs.length+2*j+13)
      true j (store (result x) (.input b :: xs)) :=
  framed (result x) j xs b (safePrefix x j lt) e dense

end ATL.Complexity.CopyLabel
