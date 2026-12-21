import ATL.Encoding.ArrivalLayerControl

/-! Local passes over one suffix. The action mark stack is reused as
both the length increment and the source of the new action field. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack MenuControl

theorem unary_append (m n : Nat) : unary (m+n) = unary m ++ unary n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,unary,ih,unary,List.cons_append]

theorem header (n : Nat) (w : Word) : putHeader n w = unary n ++ false::w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [putHeader,unary,List.cons_append,ih]

theorem grow (s l r o : Word) (a i : Nat) :
    Local.run prog (a+1) (st .grow s l r o a i 0) =
      st .length s l r (push (unary (a+1)) o) 0 (i+a) 0 := by
  induction a generalizing o i with
  | zero => rfl
  | succ a ih =>
    rw [Local.run,show Local.step prog (st .grow s l r o (a+1) i 0) =
      st .grow s l r (true::o) a (i+1) 0 from rfl,ih]
    simp [push,unary,List.append_assoc,Nat.succ_add]
    rfl

theorem measure (s l r o : Word) (a n i : Nat) :
    Local.run prog (n+1) (st .length s l (putHeader n r) o 0 a i) =
      st .code s (push (putHeader n []) l) r (push (putHeader n []) o) 0 a (i+n) := by
  induction n generalizing l o i with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,Local.run]
    change Local.run prog (n+1) (st .length s (true::l) (putHeader n r)
      (true::o) 0 a (i+1)) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,Nat.succ_add]
    rfl

theorem code (s l r o : Word) (a i n : Nat) :
    Local.run prog (i+1) (st .code s l r o a i n) =
      st .payload s l r (push (putHeader i []) o) (a+i) 0 n := by
  induction i generalizing o a with
  | zero => rfl
  | succ i ih =>
    rw [Local.run]
    change Local.run prog (i+1) (st .code s l r (true::o) (a+1) i n) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,Nat.succ_add]
    rfl

theorem payload (s l r o p : Word) (a : Nat) :
    Local.run prog (p.length+1) (st .payload s l (p++r) o a 0 p.length) =
      st .record s (push p l) r (push p o) a 0 0 := by
  induction p generalizing l o with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (p.length+1) (st .payload s (b::l) (p++r) (b::o) a 0 p.length) = _
    rw [ih]
    simp [push,List.append_assoc]

end ATL.Encoding.Listed.Forward.Layer
