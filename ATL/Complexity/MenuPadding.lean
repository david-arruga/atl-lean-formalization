import ATL.Complexity.TapeSplice

/-! Two ordinary zeros before the menus are transparent to the counted
reader. A positive menu always separates consecutive terminators. -/
namespace ATL.Complexity.MenuPadding
open Encoding TapeView WidthControl WidthPass WidthReturn DecisionSeq TapeInsert TapeSplice

def writeZero : Machine 2 3 where
  start := 0
  answer p := if p == 0 then none else some true
  transition _ _ := ⟨1,zero,.right⟩

abbrev addZero := follow (insertTM 1) writeZero
abbrev addPair := follow addZero addZero

theorem single (l : Strip) (w : Word) :
    DecisionLink.Call addZero l.length (plainTape l w) (2*w.length+3)
      true (zero :: l).length (plainTape (zero :: l) w) := by
  apply pass (u := 1) (TapeSplice.insert l 1 w)
  exact ⟨1,right l (raw 3 w) rfl rfl,rfl⟩

theorem pair (l : Strip) (w : Word) :
    DecisionLink.Call addPair l.length (plainTape l w) (4*w.length+6)
      true (zero :: zero :: l).length (plainTape (zero :: zero :: l) w) := by
  rw [show 4*w.length+6 = 2*w.length+3+(2*w.length+3) by omega]
  exact pass (single l w) (single (zero :: l) w)

def extend (u : Word) := u ++ [false,false]

theorem padded (u w : Word) :
    DecisionLink.Call addPair u.length (Machine.initialTape (u ++ w)) (4*w.length+6)
      true (extend u).length (Machine.initialTape (extend u ++ w)) := by
  have e : zero :: zero :: (raw 3 u).reverse = (raw 3 (extend u)).reverse := by
    simp [extend,raw,zero]
  have h := pair (raw 3 u).reverse w
  rw [e,original,original,List.length_reverse,List.length_reverse,raw,raw,
    List.length_map,List.length_map] at h
  exact h

end ATL.Complexity.MenuPadding
