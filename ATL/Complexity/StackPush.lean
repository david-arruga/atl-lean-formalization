import ATL.Complexity.StripCursor

/-! Extend a partially constructed stack by one cell, returning to the
delimiter. The inserted cell may be a separator or a truth bit. -/
namespace ATL.Complexity.StackPush
open Encoding DecisionLink TickPath RegionTape StackTravel StripCursor

def machine (y : Cell) : Machine 4 21 where
  start := 0
  answer p := if p == 3 then some true else none
  transition p x :=
    if p == 0 then ⟨1,x,.left⟩
    else if p == 1 then
      if x = .blank then ⟨2,y,.right⟩ else ⟨1,x,.left⟩
    else if x = .blank then ⟨3,x,.stay⟩ else ⟨2,x,.right⟩

theorem call (s : Tape 21) (xs : Strip) (y : Cell) (base : clear s)
    (dense : Symbol.blank ∉ xs) :
    Call (machine y) (-3) (store s xs) (2*xs.length+3) true (-3) (store s (y :: xs)) := by
  have a := InputCursor.unchanged (M := machine y) (p := 0) (q := 1) (m := .left)
    rfl (show store s xs (-3) = _ from rfl) rfl
  have b := backward s xs [] (M := machine y) (p := 1) rfl (by
    intro c h
    have ne : c ≠ .blank := by intro e; exact dense (e ▸ h)
    simp [machine,ne])
  rw [List.append_nil] at b
  have c := CellSweep.changeCell (M := machine y) (p := 1) (q := 2) (m := .right)
    (y := y) rfl (before s xs base) rfl
  rw [show origin xs-1+Motion.right.offset = origin xs by simp [Motion.offset],
    show origin xs-1 = origin (y :: xs) by simp [origin]; omega,← cons,show origin (y :: xs) = origin xs-1 by simp [origin]; omega] at c
  have d := forward s [y] xs [] (M := machine y) (p := 2) rfl (by
    intro z h
    have ne : z ≠ .blank := by intro e; exact dense (e ▸ h)
    simp [machine,ne])
  simp only [List.append_nil,List.singleton_append] at d
  have e : store s (y :: xs) (-3) = .blank := by
    rw [keep _ _ _ (by omega),base _ (by omega)]
  have z := InputCursor.unchanged (M := machine y) (p := 2) (q := 3) (m := .stay) rfl e rfl
  rw [show 2*xs.length+3 = 1+xs.length+1+xs.length+1 by omega]
  exact ⟨_,join (join (join (join a b) c) d) z,rfl⟩

def partialStack {q : Nat} (w : Word) (st : List (RegionPass.Report q)) :=
  TapeView.raw 21 w ++ sep :: cells st

theorem partialDense {q : Nat} (w : Word) (st : List (RegionPass.Report q)) :
    Symbol.blank ∉ partialStack w st := by
  simp [partialStack,TapeView.raw,sep,CellSweep.dense]

theorem partialSize {q : Nat} (w : Word) (st : List (RegionPass.Report q)) :
    (partialStack w st).length = w.length+1+st.length*(q+1) := by
  simp [partialStack,TapeView.raw,RegionTape.length]; omega

end ATL.Complexity.StackPush
