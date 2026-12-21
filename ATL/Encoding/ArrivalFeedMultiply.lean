import ATL.Encoding.ArrivalFeedFields

/-! One copy of the running product for each unary action mark.
The zero delimiter replaces the old product by the accumulated copies. -/
namespace ATL.Encoding.Listed.Forward.Feed
variable (i r s c w o : Word) (n p k d b m t a : Nat)

theorem copy :
    run (m+1) (st .copy i r s c w o n p k d b m t a) =
      st .back i r s c w o n p k d b 0 (t+m) (a+m) := by
  induction m generalizing t a with
  | zero => rfl
  | succ m ih =>
    rw [show t+m.succ = t+1+m by omega,show a+m.succ = a+1+m by omega]
    exact ih (t+1) (a+1)

theorem back :
    run (t+1) (st .back i r s c w o n p k d b m t a) =
      st .digit i r s c w o n p k d b (m+t) 0 a := by
  induction t generalizing m with
  | zero => rfl
  | succ t ih =>
    rw [show m+t.succ = m+1+t by omega]
    exact ih (m+1)

theorem erase :
    run (m+1) (st .erase i r s c w o n p k d b m 0 a) =
      st .move i r s c w o n p k d b 0 0 a := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem move :
    run (a+1) (st .move i r s c w o n p k d b m 0 a) =
      st .player i r s c w o n p k d b (m+a) 0 0 := by
  induction a generalizing m with
  | zero => rfl
  | succ a ih =>
    rw [show m+a.succ = m+1+a by omega]
    exact ih (m+1)

def price (m a z : Nat) := z*(2*m+3) + m + (a+m*z) + 3

theorem digit (z : Nat) :
    run (price m a z) (st .digit (putHeader z i) r s c w o n p k d b m 0 a) =
      st .player i r (MenuControl.push (putHeader z []) s) c w o n p k d b (a+m*z) 0 0 := by
  induction z generalizing s a with
  | zero =>
    rw [show price m a 0 = ((m+1)+(a+1))+1 by simp [price]; omega,run]
    change run _ (st .erase i r (false::s) c w o n p k d b m 0 a) = _
    rw [add,erase,move,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
    rfl
  | succ z ih =>
    have e : price m a (z+1) = ((m+1)+((m+1)+price m (a+m) z))+1 := by
      unfold price
      rw [Nat.mul_succ m z,Nat.succ_mul z]
      omega
    rw [e,putHeader,run]
    change run _ (st .copy (putHeader z i) r (true::s) c w o n p k d b m 0 a) = _
    rw [add,copy,Nat.zero_add,add,back,Nat.zero_add,ih,putHeader]
    simp [MenuControl.push,List.append_assoc,show a+m*(z+1) = a+m+m*z by rw [Nat.mul_succ]; omega]

end ATL.Encoding.Listed.Forward.Feed
