import ATL.Encoding.ArrivalCensusMultiply

/-! The product is the number of records. All preceding bits
remain under the reversed menu on the history stack. -/
namespace ATL.Encoding.Listed.Forward.Census
open MenuControl
open Feed (price menuTime)
variable (i s : Word) (n r p k d v b m : Nat)

theorem reset :
    Local.run prog (b+1) (st (.menu .reset) i s n r p k d b m 0 0 v) =
      st (.menu .dest) i s n r p (k+b) d 0 m 0 0 v := by
  induction b generalizing k with
  | zero => rfl
  | succ b ih =>
    rw [show k+b.succ = k+1+b by omega]
    exact ih (k+1)

theorem players {j : Nat} (f : Menus j) :
    Local.run prog (menuTime f m) (st (.menu .player) (input f ++ i) s n r p j d b m 0 0 v) =
      st (.menu .reset) i (push (input f) s) n r p 0 d (b+j) (m*entries f) 0 0 v := by
  induction j generalizing s b m with
  | zero => rw [entries,Nat.mul_one]; rfl
  | succ j ih =>
    rw [menuTime,input_step,← putHeader_append,Local.run]
    change Local.run prog _ (st (.menu .digit) (putHeader (f 0).val (input (tailMenus f) ++ i)) s n r p j d (b+1) m 0 0 v) = _
    rw [Local.add,digit,Nat.zero_add,ih,entries,Nat.mul_comm (entries _),← Nat.mul_assoc,
      show b+(j+1) = b+1+j by omega]
    have a : putHeader (f 0).val (input (tailMenus f)) =
        putHeader (f 0).val [] ++ input (tailMenus f) := by rw [← putHeader_append]; rfl
    rw [a,push_append]


theorem menus (f : Menus k) :
    Local.run prog (menuTime f 1 + ((k+1)+1))
      (st (.menu .player) (input f ++ i) s n r p k d 0 1 0 0 v) =
      st .dest i (push (input f) s) n r p k d 0 (entries f) 0 0 v := by
  rw [Local.add,players,Nat.zero_add,Nat.one_mul,Local.add,reset,Nat.zero_add]
  rfl

end ATL.Encoding.Listed.Forward.Census
