import ATL.Encoding.ArrivalCensusMenus

/-! Count whole destination fields. Even a field consisting entirely
of zero bits contributes one to the running total. -/
namespace ATL.Encoding.Listed.Forward.Census
open MenuControl
variable (i s : Word) (n r p k d b m v : Nat)

theorem take (w : Word) :
    Local.run prog (w.length+1) (st .take (w++i) s n r p k w.length b m 0 0 v) =
      st .restore i (push w s) n r p k 0 (b+w.length) m 0 0 (v+1) := by
  induction w generalizing s b with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    change Local.run prog (w.length+1)
      (st .take (w++i) (x::s) n r p k w.length (b+1) m 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+w.length = b+(w.length+1) by omega]

theorem restore :
    Local.run prog (b+1) (st .restore i s n r p k d b m 0 0 v) =
      st .dest i s n r p k (d+b) 0 m 0 0 v := by
  induction b generalizing d with
  | zero => rfl
  | succ b ih =>
    rw [show d+b.succ = d+1+b by omega]
    exact ih (d+1)

theorem destinations (w : Word) (len : w.length = m*d) :
    Local.run prog (m*(2*d+3)+1) (st .dest (w++i) s n r p k d 0 m 0 0 v) =
      boundary i (push w s) n r p k d (v+m) := by
  induction m generalizing w s v with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    rw [Nat.zero_mul]
    rfl
  | succ m ih =>
    rw [Nat.succ_mul] at len
    let a := w.take d
    let u := w.drop d
    have e : w = a ++ u := (List.take_append_drop ..).symm
    have g : a.length = d := by simp [a]; omega
    have l : u.length = m*d := by simp [u]; omega
    have f := take (u++i) s n r p k 0 m v a
    rw [g,Nat.zero_add] at f
    rw [show (m+1)*(2*d+3)+1 = ((d+1)+((d+1)+(m*(2*d+3)+1)))+1 by
      rw [Nat.succ_mul]; omega,e,List.append_assoc,Local.run]
    change Local.run prog _ (st .take (a++(u++i)) s n r p k d 0 m 0 0 v) = _
    rw [Local.add,f,Local.add,restore,Nat.zero_add,ih _ _ _ l,push_append,
      show v+(m+1) = v+1+m by omega]

end ATL.Encoding.Listed.Forward.Census
