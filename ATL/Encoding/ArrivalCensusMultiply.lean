import ATL.Encoding.ArrivalCensusControl

/-! Exact loop costs under the new wiring. The row counters, width
and total are unchanged while a factor is being read. -/
namespace ATL.Encoding.Listed.Forward.Census
open Feed (price menuTime)
variable (i s : Word) (n r p k d v b m t a : Nat)

theorem multiply :
    Local.run prog (m+1) (st (.menu .copy) i s n r p k d b m t a v) =
      st (.menu .back) i s n r p k d b 0 (t+m) (a+m) v := by
  induction m generalizing t a with
  | zero => rfl
  | succ m ih =>
    rw [show t+m.succ = t+1+m by omega,show a+m.succ = a+1+m by omega]
    exact ih (t+1) (a+1)

theorem back :
    Local.run prog (t+1) (st (.menu .back) i s n r p k d b m t a v) =
      st (.menu .digit) i s n r p k d b (m+t) 0 a v := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [show m+t.succ = m+1+t by omega]
    exact ih (m+1)

theorem erase :
    Local.run prog (m+1) (st (.menu .erase) i s n r p k d b m 0 a v) =
      st (.menu .move) i s n r p k d b 0 0 a v := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem move :
    Local.run prog (a+1) (st (.menu .move) i s n r p k d b m 0 a v) =
      st (.menu .player) i s n r p k d b (m+a) 0 0 v := by
  induction a generalizing m with
  | zero => rfl
  | succ a ih =>
    rw [show m+a.succ = m+1+a by omega]
    exact ih (m+1)

theorem digit (z : Nat) :
    Local.run prog (price m a z) (st (.menu .digit) (putHeader z i) s n r p k d b m 0 a v) =
      st (.menu .player) i (MenuControl.push (putHeader z []) s) n r p k d b (a+m*z) 0 0 v := by
  induction z generalizing s a with
  | zero =>
    rw [show price m a 0 = ((m+1)+(a+1))+1 by simp [price]; omega,Local.run]
    change Local.run prog _ (st (.menu .erase) i (false::s) n r p k d b m 0 a v) = _
    rw [Local.add,erase,move,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
    rfl
  | succ z ih =>
    have e : price m a (z+1) = ((m+1)+((m+1)+price m (a+m) z))+1 := by
      unfold price
      rw [Nat.mul_succ m z,Nat.succ_mul z]
      omega
    rw [e,putHeader,Local.run]
    change Local.run prog _ (st (.menu .copy) (putHeader z i) (true::s) n r p k d b m 0 a v) = _
    rw [Local.add,multiply,Nat.zero_add,Local.add,back,Nat.zero_add,ih,putHeader]
    simp [MenuControl.push,List.append_assoc,show a+m*(z+1) = a+m+m*z by rw [Nat.mul_succ]; omega]


end ATL.Encoding.Listed.Forward.Census
