import ATL.Complexity.ATSDialogueTransfer

namespace ATL.Complexity.ATSSequential.Tests
open Encoding ATSSNSAT

/-- After the one-bit empty-source header and both presence bits,
accept if and only if the first previous-answer slot is false. -/
private def invert : Machine 6 0 where
  start := 0
  answer q := if q.val < 4 then none else some (q.val == 4)
  transition q x :=
    if q.val == 0 then ⟨1,x,.right⟩
    else if q.val == 1 then ⟨2,x,.right⟩
    else if q.val == 2 then ⟨3,x,.right⟩
    else ⟨if x = .input false then 4 else 5,x,.stay⟩

private def x := game invert 5 2 0 []
private def z : Fin 2 → Bool := fun _ => false
private def a : Fin 2 → Bool := fun _ => true

#guard input [] a 0 [] == [false,false,false,false,false]
#guard input [] a 1 [] == [false,true,false,true,false]
#guard input [] z 1 [] == [false,true,false,false,false]
#guard invert.observe (input [] a 0 []) 5 == some true
#guard invert.observe (input [] a 1 []) 5 == some false
#guard invert.observe (input [] z 1 []) 5 == some true
#guard exponent 0 0 0 == 3
#guard exponent 2 3 4 == 40

private theorem law (r : Fin 2) :
    answer x r = true ↔ invert.observe (input [] (answer x) r []) 5 = some true := by
  rw [solves x r,show x = game invert 5 2 0 [] from rfl,one _ _ _ _ _ _ _ (by decide)]
  constructor
  · rintro ⟨v,l,h⟩
    rw [List.length_eq_zero_iff.mp l] at h
    exact h
  · exact fun h => ⟨[],rfl,h⟩

private theorem first : answer x 0 = true := by
  rw [law,input_eq [] [] (0 : Fin 2) (a:=answer x) (b:=z) (by intro i h; omega)]
  rfl

private theorem last : answer x 1 ≠ true := by
  rw [Ne,law,input_eq [] [] (1 : Fin 2) (a:=answer x) (b:=a) (by
    intro i h
    have e : i = 0 := by omega
    rw [e,first]
    rfl)]
  decide

example : ¬ ATSOnWords.Holds (build invert 5 2 0 [] (by decide)).out := by
  rw [build_eq,last_word]
  exact last

example : 2*0+1+(2+2+0) ≤ 5 := by decide
example : ¬ (2*0+1+(2+2+0) ≤ 4) := by decide

end ATL.Complexity.ATSSequential.Tests
