import ATL.Complexity.ATSOraclePrefix

namespace ATL.Complexity.ATSOracleTape.Tests
open Encoding

/- Write a two-bit query, branch on its answer, submit a second
query immediately to test clearing, then halt. -/
private def T : Table 6 0 where
  start := 0
  answer q := if q.val < 4 then none else some (q.val == 4)
  instruction q x :=
    if q.val == 0 then .ordinary ⟨1,x,.right⟩ (some true)
    else if q.val == 1 then .ordinary ⟨2,x,.left⟩ (some false)
    else if q.val == 2 then .ask 5 3 else .ask 4 5

private def O : Word → Bool := fun u => u == [true,false]
private def constant : Word → Bool := fun _ => true
private def budget : Nat → Nat := fun _ => 4
private def C := controller T budget
private def z : Fin 4 → Bool := fun _ => false
private def a : Fin 4 → Bool := fun _ => true

#guard (run T O [] 2).buffer == [true,false]
#guard (run T O [] 3).buffer == []
#guard (run T O [] 3).work.control.val == 3
#guard written T O [] 3 == 2
#guard written T O [] 4 == 2
#guard observe T O [] 3 == none
#guard observe T O [] 4 == some true
#guard observe T constant [] 4 == some false
#guard observe T (fun _ => false) [] 3 == some false
#guard List.ofFn (ATSDialogue.stream C O [] 4) == [true,false,true,true]
#guard List.ofFn (ATSDialogue.stream C constant [] 4) == [true,true,false,false]
#guard List.ofFn (ATSDialogue.stream (controller T (fun _ => 3)) O [] 4) ==
  [true,false,false,false]
#guard (cursor T budget [] a 1).2 == 1
#guard (cursor T budget [] a 2).2 == 0
#guard (cursor T budget [] z 2).1.work.control.val == 5

example : DecidesWithin T O (fun _ => True) 2 := by
  intro w
  have b : 4 ≤ clock 2 w.length :=
    Nat.pow_le_pow_left (show 2 ≤ w.length+2 by omega) 2
  have t : ∀ i ≥ 4, run T O w i = run T O w 4 := by
    intro i le
    induction le with
    | refl => rfl
    | step _ ih => rw [run,ih]; rfl
  exact ⟨true,by rw [observe,t _ b]; rfl,by simp⟩

example : ATSDialogue.Decides C O (fun _ => True) 2 := by
  intro w
  have b : 4 ≤ (w.length+2)^2 :=
    Nat.pow_le_pow_left (show 2 ≤ w.length+2 by omega) 2
  exact ⟨2,by omega,true,rfl,by simp⟩

example (f : Fin 4 → Bool) : ∃ b, C.poll (cursor T budget [] f 4) = .halt b :=
  bounded T budget [] f 4 (Nat.le_refl _)

end ATL.Complexity.ATSOracleTape.Tests
