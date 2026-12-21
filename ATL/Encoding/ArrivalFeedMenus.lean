import ATL.Encoding.ArrivalFeedMultiply

/-! Read all menu fields, preserving their reverse for the row machine.
The product includes the width of one original state identifier. -/
namespace ATL.Encoding.Listed.Forward.Feed
open MenuControl
variable (i r s c w o : Word) (n p k d b m : Nat)

theorem reset :
    run (b+1) (st .reset i r s c w o n p k d b m 0 0) =
      st .dest i r s c w o n p (k+b) d 0 m 0 0 := by
  induction b generalizing k with
  | zero => rfl
  | succ b ih =>
    rw [show k+b.succ = k+1+b by omega]
    exact ih (k+1)

def menuTime : {j : Nat} → Menus j → Nat → Nat
  | 0,_,_ => 1
  | _+1,f,v => (price v 0 (f 0).val + menuTime (tailMenus f) (v*(f 0).val)) + 1

theorem players {j : Nat} (f : Menus j) :
    run (menuTime f m) (st .player (input f ++ i) r s c w o n p j d b m 0 0) =
      st .reset i r (push (input f) s) c w o n p 0 d (b+j) (m*entries f) 0 0 := by
  induction j generalizing s b m with
  | zero => rw [entries,Nat.mul_one]; rfl
  | succ j ih =>
    rw [menuTime,input_step,← putHeader_append,run]
    change run _ (st .digit (putHeader (f 0).val (input (tailMenus f) ++ i)) r s c w o n p j d (b+1) m 0 0) = _
    rw [add,digit,Nat.zero_add,ih,entries,Nat.mul_comm (entries _),← Nat.mul_assoc,
      show b+(j+1) = b+1+j by omega]
    have a : putHeader (f 0).val (input (tailMenus f)) =
        putHeader (f 0).val [] ++ input (tailMenus f) := by rw [← putHeader_append]; rfl
    rw [a,push_append]

theorem menus (f : Menus k) :
    run (menuTime f d + (k+1)) (st .player (input f ++ i) r [] c w o n p k d 0 d 0 0) =
      st .dest i r (input f).reverse c w o n p k d 0 (entries f*d) 0 0 := by
  rw [add,players,Nat.zero_add,reset,Nat.zero_add,Nat.mul_comm d,push,List.append_nil]

end ATL.Encoding.Listed.Forward.Feed
