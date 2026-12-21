import ATL.Encoding.ArrivalPreambleControl

/-! Write both size fields. Preserve a mark for every key, then turn
the point field while debiting one target-width mark per saved bit. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open MenuControl
variable (l r o : Word) (u n k d w s : Nat)

theorem capacity :
    Local.run prog (u+1) (boot l o u n d w) =
      st .keys l [] (push (putHeader u []) o) 0 n 0 d w 0 [] [] := by
  induction u generalizing o with
  | zero => rfl
  | succ u ih =>
    rw [Local.run]
    change Local.run prog (u+1) (boot l (true::o) u n d w) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc]

theorem keys :
    Local.run prog (n+1) (st .keys l [] o 0 n k d w 0 [] []) =
      st .flip l [] (push (putHeader n []) o) 0 0 (k+n) d w 0 [] [] := by
  induction n generalizing o k with
  | zero => rfl
  | succ n ih =>
    rw [Local.run]
    change Local.run prog (n+1) (st .keys l [] (true::o) 0 n (k+1) d w 0 [] []) = _
    rw [ih,putHeader]
    simp [push,List.append_assoc,show k+1+n = k+(n+1) by omega]

theorem flip :
    Local.run prog (l.length+1) (st .flip l r o 0 0 k d (w+l.length) s [] []) =
      st .pad [] (push l r) o 0 0 k d w (s+l.length) [] [] := by
  induction l generalizing r s with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (l.length+1) (st .flip l (x::r) o 0 0 k d (w+l.length) (s+1) [] []) = _
    rw [ih]
    simp [push,List.append_assoc,show s+1+l.length = s+(l.length+1) by omega]

theorem pad :
    Local.run prog (w+1) (st .pad [] r o 0 0 k d w s [] []) =
      st .restore [] r (List.replicate w false ++ o) 0 0 k d 0 (s+w) [] [] := by
  induction w generalizing s o with
  | zero => rfl
  | succ w ih =>
    rw [Local.run]
    change Local.run prog (w+1) (st .pad [] r (false::o) 0 0 k d w (s+1) [] []) = _
    rw [ih,show s+1+w = s+(w+1) by omega,List.replicate_succ',List.append_assoc]
    rfl

end ATL.Encoding.Listed.Forward.Preamble
