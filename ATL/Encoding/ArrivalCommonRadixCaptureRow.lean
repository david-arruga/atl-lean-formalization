import ATL.Encoding.ArrivalCommonRadixCapture

/-! The two histories differ even for one row. The second grows by
exactly the destination field, with no prefixed tags or menu digits. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Capture
open MenuControl Slices
variable (o i s : Word) (n r p k d b m v : Nat)

theorem take (w : Word) :
    Local.run prog (w.length+1) (st o .take (w++i) s n r p k w.length b m 0 0 v) =
      st (push w o) .restore i (push w s) n r p k 0 (b+w.length) m 0 0 (v+1) := by
  induction w generalizing o s b with
  | nil => rfl
  | cons x w ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    change Local.run prog (w.length+1)
      (st (x::o) .take (w++i) (x::s) n r p k w.length (b+1) m 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+w.length = b+(w.length+1) by omega]

theorem restore :
    Local.run prog (b+1) (st o .restore i s n r p k d b m 0 0 v) =
      st o .dest i s n r p k (d+b) 0 m 0 0 v := by
  induction b generalizing d with
  | zero => rfl
  | succ b ih =>
    rw [show d+b.succ = d+1+b by omega]
    exact ih (d+1)

theorem destinations (w : Word) (len : w.length = m*d) :
    Local.run prog (m*(2*d+3)+1) (st o .dest (w++i) s n r p k d 0 m 0 0 v) =
      boundary (push w o) i (push w s) n r p k d (v+m) := by
  induction m generalizing o w s v with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    rw [Nat.zero_mul,show push [] o = o by simp [push]]
    rfl
  | succ m ih =>
    rw [Nat.succ_mul] at len
    let a := w.take d
    let u := w.drop d
    have e : w = a ++ u := (List.take_append_drop ..).symm
    have g : a.length = d := by simp [a]; omega
    have l : u.length = m*d := by simp [u]; omega
    have f := take o (u++i) s n r p k 0 m v a
    rw [g,Nat.zero_add] at f
    rw [show (m+1)*(2*d+3)+1 = ((d+1)+((d+1)+(m*(2*d+3)+1)))+1 by
      rw [Nat.succ_mul]; omega,e,List.append_assoc,Local.run]
    change Local.run prog _ (st o .take (a++(u++i)) s n r p k d 0 m 0 0 v) = _
    rw [Local.add,f,Local.add,restore,Nat.zero_add,ih _ _ _ _ l,push_append,push_append,
      show v+(m+1) = v+1+m by omega]

theorem labels (l : Word) :
    Local.run prog (l.length+1) (st o .labels (l++i) s n r l.length k d b 0 0 0 v) =
      st o .mask i (push l s) n r 0 k d (b+l.length) 0 0 0 v := by
  induction l generalizing s b with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,List.cons_append,Local.run]
    change Local.run prog (l.length+1)
      (st o .labels (l++i) (x::s) n r l.length k d (b+1) 0 0 0 v) = _
    rw [ih]
    simp [push,List.append_assoc,show b+1+l.length = b+(l.length+1) by omega]

theorem mask :
    Local.run prog (b+1) (st o .mask i s n r p k d b 0 0 0 v) =
      st o (.menu .player) i s n r (p+b) k d 0 1 0 0 v := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [show p+b.succ = p+1+b by omega]
    exact ih (p+1)

theorem row (y : Part k p) (len : y.dest.length = entries y.menus*d) :
    Local.run prog (Census.rowTime d y) (boundary o (Feed.raw y ++ i) s (n+1) r p k d v) =
      boundary (push y.dest o) i (push (Feed.raw y) s) n (r+1) p k d (v+1+entries y.menus) := by
  have g := labels o (input y.menus ++ (y.dest ++ i)) s n (r+1) k d 0 (v+1) y.labels.toList
  rw [Vector.length_toList,Nat.zero_add] at g
  rw [Census.rowTime,Feed.raw,List.append_assoc,List.append_assoc,Local.run]
  change Local.run prog _ (st o .labels (y.labels.toList ++ (input y.menus ++ (y.dest ++ i)))
    s n (r+1) p k d 0 0 0 0 (v+1)) = _
  rw [Local.add,g,Local.add,mask,Nat.zero_add,Local.add,menus,destinations _ _ _ _ _ _ _ _ _ _ _ len,
    push_append,push_append]

end ATL.Encoding.Listed.Forward.Common.Restricted.Capture
