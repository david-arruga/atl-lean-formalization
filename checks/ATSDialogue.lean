import ATL.Complexity.ATSDialogueTransfer

namespace ATL.Complexity.ATSDialogue.Tests
open Encoding

/- A first positive response leads to a second, negative response.
A negative first response instead causes immediate rejection. -/
private def protocol : Controller Nat where
  start _ := 0
  poll u := match u with
    | 0 => .ask [true] (fun b => if b then 1 else 2)
    | 1 => .ask [false] (fun b => if b then 2 else 3)
    | 2 => .halt false
    | _ => .halt true
private def bit : Word → Bool := fun u => u.head?.getD false
private def no : Word → Bool := fun _ => false
private def yes : Word → Bool := fun _ => true

#guard List.ofFn (stream protocol bit [] 4) == [true,false,true,true]
#guard List.ofFn (stream protocol no [] 4) == [false,false,false,false]
#guard List.ofFn (stream protocol yes [] 4) == [true,true,false,false]
#guard replay protocol [] (stream protocol bit [] 4) 2 == 3
#guard replay protocol [] (stream protocol yes [] 4) 2 == 2
#guard run protocol no [] 4 == 2
#guard run protocol bit [] 4 == 3

example (w : Word) (p : Nat) (h : 2 < p) :
    stream protocol bit w p ⟨p-1,by omega⟩ = true :=
  final protocol bit (by omega) h rfl

example (w : Word) (p : Nat) (h : 1 < p) :
    stream protocol no w p ⟨p-1,by omega⟩ = false :=
  final protocol no (by omega) h rfl

example : Decides protocol bit (fun _ => True) 2 := by
  intro w
  refine ⟨2,?_,true,rfl,by simp⟩
  have t := Nat.pow_le_pow_left (show 2 ≤ w.length+2 by omega) 2
  omega

end ATL.Complexity.ATSDialogue.Tests
