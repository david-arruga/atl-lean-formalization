import ATL.Encoding.ArrivalPreambleFields

/-! A point has the same value after zero extension. Positivity of the
width covers the singleton domain. The index itself may be nonzero. -/
namespace ATL.Encoding.Listed.Forward.Preamble
open MenuControl Complexity.IndexOrder
variable (r o : Word) (k d w s : Nat)

theorem restore :
    Local.run prog (s+1) (st .restore [] r o 0 0 k d w s [] []) =
      st .point [] r o 0 0 k d (w+s) 0 [] [] := by
  induction s generalizing w with
  | zero => rfl
  | succ s ih =>
    rw [show w+s.succ = w+1+s by omega]
    exact ih (w+1)

theorem send :
    Local.run prog (r.length+1) (st .point [] r o 0 0 k d w 0 [] []) =
      st .zero [] [] (push r o) 0 0 k d w 0 [] [] := by
  induction r generalizing o with
  | nil => rfl
  | cons x r ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (r.length+1) (st .point [] r (x::o) 0 0 k d w 0 [] []) = _
    rw [ih]
    simp [push,List.append_assoc]

theorem mono (q u : Nat) (h : q ≤ u) : indexWidth q ≤ indexWidth u :=
  (indexWidth_le_iff q _).mpr ⟨indexWidth_pos _,Nat.le_trans h (indexWidth_fits _)⟩

theorem leading (n : Nat) (x : Word) :
    value (List.replicate n false ++ x) = value x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih

theorem extend {q u : Nat} (i : Fin q) (j : Fin u) (h : q ≤ u) (e : i.val = j.val) :
    List.replicate (indexWidth u - indexWidth q) false ++ putIndex i [] = putIndex j [] := by
  apply Complexity.IndexOrder.unique
  · have := mono q u h
    simp only [List.length_append,List.length_replicate,putIndex_length,List.length_nil]
    omega
  · rw [leading,index,index,e]

theorem point (h : r.length ≤ w) :
    Local.run prog ((r.length+1) + ((w-r.length+1) + ((w+1) + (r.length+1))))
      (st .flip (push r []) [] o 0 0 k d w 0 [] []) =
      st .zero [] [] (push (List.replicate (w-r.length) false ++ r) o) 0 0 k d w 0 [] [] := by
  have g := flip (push r []) [] o k d (w-r.length) 0
  simp only [push,List.append_nil,List.length_reverse,List.reverse_reverse,Nat.zero_add,
    Nat.sub_add_cancel h] at g
  simp only [push,List.append_nil] at g ⊢
  rw [Local.add,g,Local.add,pad,Nat.add_sub_of_le h,Local.add,restore,Nat.zero_add,send]
  simp [push,List.append_assoc]

end ATL.Encoding.Listed.Forward.Preamble
