import ATL.Encoding.ArrivalCommonRadixPreamble

/-! A second write during the successful take branch saves the original
reference bits. No other branch writes that stack. The original history
is independent, and is still used for the complete rewind. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Capture
open Stack
open Census (PC)

def rule (q : PC) (h : Bank (Option Bool)) : PC × Bank Op :=
  let z := Census.rule q h
  match q,h.width,h.right with
  | .take,some _,some b => (z.1,{ z.2 with out := .push b })
  | _,_,_ => z

def prog : Local.Program PC := ⟨rule,Census.prog.final⟩

def st (o : Word) (q : PC) (i s : Word) (n r p k d b m t a v : Nat) : Local.State PC :=
  let x := Census.st q i s n r p k d b m t a v
  ⟨q,{ x.data with out := o }⟩

def boundary (o i s : Word) (n r p k d v : Nat) := st o .next i s n r p k d 0 0 0 0 v

variable (o : Word)

open Feed (price menuTime)
variable (i s : Word) (n r p k d v b m t a : Nat)

theorem multiply :
    Local.run prog (m+1) (st o (.menu .copy) i s n r p k d b m t a v) =
      st o (.menu .back) i s n r p k d b 0 (t+m) (a+m) v := by
  induction m generalizing t a with
  | zero => rfl
  | succ m ih =>
    rw [show t+m.succ = t+1+m by omega,show a+m.succ = a+1+m by omega]
    exact ih (t+1) (a+1)

theorem back :
    Local.run prog (t+1) (st o (.menu .back) i s n r p k d b m t a v) =
      st o (.menu .digit) i s n r p k d b (m+t) 0 a v := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [show m+t.succ = m+1+t by omega]
    exact ih (m+1)

theorem erase :
    Local.run prog (m+1) (st o (.menu .erase) i s n r p k d b m 0 a v) =
      st o (.menu .move) i s n r p k d b 0 0 a v := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem move :
    Local.run prog (a+1) (st o (.menu .move) i s n r p k d b m 0 a v) =
      st o (.menu .player) i s n r p k d b (m+a) 0 0 v := by
  induction a generalizing m with
  | zero => rfl
  | succ a ih =>
    rw [show m+a.succ = m+1+a by omega]
    exact ih (m+1)

theorem digit (z : Nat) :
    Local.run prog (price m a z) (st o (.menu .digit) (putHeader z i) s n r p k d b m 0 a v) =
      st o (.menu .player) i (MenuControl.push (putHeader z []) s) n r p k d b (a+m*z) 0 0 v := by
  induction z generalizing s a with
  | zero =>
    rw [show price m a 0 = ((m+1)+(a+1))+1 by simp [price]; omega,Local.run]
    change Local.run prog _ (st o (.menu .erase) i (false::s) n r p k d b m 0 a v) = _
    rw [Local.add,erase o,move o,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
    rfl
  | succ z ih =>
    have e : price m a (z+1) = ((m+1)+((m+1)+price m (a+m) z))+1 := by
      unfold price
      rw [Nat.mul_succ m z,Nat.succ_mul z]
      omega
    rw [e,putHeader,Local.run]
    change Local.run prog _ (st o (.menu .copy) (putHeader z i) (true::s) n r p k d b m 0 a v) = _
    rw [Local.add,multiply o,Nat.zero_add,Local.add,back o,Nat.zero_add,ih,putHeader]
    simp [MenuControl.push,List.append_assoc,show a+m*(z+1) = a+m+m*z by rw [Nat.mul_succ]; omega]



open MenuControl
open Feed (price menuTime)


theorem reset :
    Local.run prog (b+1) (st o (.menu .reset) i s n r p k d b m 0 0 v) =
      st o (.menu .dest) i s n r p (k+b) d 0 m 0 0 v := by
  induction b generalizing k with
  | zero => rfl
  | succ b ih =>
    rw [show k+b.succ = k+1+b by omega]
    exact ih (k+1)

theorem players {j : Nat} (f : Menus j) :
    Local.run prog (menuTime f m) (st o (.menu .player) (input f ++ i) s n r p j d b m 0 0 v) =
      st o (.menu .reset) i (push (input f) s) n r p 0 d (b+j) (m*entries f) 0 0 v := by
  induction j generalizing s b m with
  | zero => rw [entries,Nat.mul_one]; rfl
  | succ j ih =>
    rw [menuTime,input_step,← putHeader_append,Local.run]
    change Local.run prog _ (st o (.menu .digit) (putHeader (f 0).val (input (tailMenus f) ++ i)) s n r p j d (b+1) m 0 0 v) = _
    rw [Local.add,digit o,Nat.zero_add,ih,entries,Nat.mul_comm (entries _),← Nat.mul_assoc,
      show b+(j+1) = b+1+j by omega]
    have a : putHeader (f 0).val (input (tailMenus f)) =
        putHeader (f 0).val [] ++ input (tailMenus f) := by rw [← putHeader_append]; rfl
    rw [a,push_append]


theorem menus (f : Menus k) :
    Local.run prog (menuTime f 1 + ((k+1)+1))
      (st o (.menu .player) (input f ++ i) s n r p k d 0 1 0 0 v) =
      st o .dest i (push (input f) s) n r p k d 0 (entries f) 0 0 v := by
  rw [Local.add,players o,Nat.zero_add,Nat.one_mul,Local.add,reset o,Nat.zero_add]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Capture
