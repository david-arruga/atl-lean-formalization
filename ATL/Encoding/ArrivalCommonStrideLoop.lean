import ATL.Encoding.ArrivalCommonStridePass

/-! Exact stack-level schedule for contiguous blocks. After each block
one silent add advances directly to the next start. This includes a final
unused advance, so no test for the last item is needed. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Stride

def payload (b : Nat) (xs : List Nat) := xs.flatMap fun i => (reg b i).reverse

def blockTime (b w : Nat) :=
  1 + w*(2*b+3) + (2*b+3) + (w+1)

theorem items (m n w p b x y : Nat) (o : Word) :
    Local.run prog (w*(2*b+3)) (ready .item m n w p b x y o) =
      ready .item (m+w) n 0 (p+w) b (x+w) y ((payload b (List.range' x w)).reverse ++ o) := by
  induction w generalizing x o p m with
  | zero => simp [payload,Local.run]
  | succ w ih =>
    rw [Nat.succ_mul,Nat.add_comm,Local.add,show 2*b+3 = (2*b+2)+1 by rfl,Local.run]
    change Local.run prog _ (Local.run prog _ (ready (.scan true true) (m+1) n w (p+1) b x y o)) = _
    rw [pass]
    simp only [if_true,ih,payload,List.range',List.flatMap_cons,List.reverse_append,
      List.reverse_reverse,List.append_assoc]
    rw [show m+1+w = m+w.succ by omega,show p+1+w = p+w.succ by omega,show x+1+w = x+w.succ by omega]

theorem rewind (m n w p b x y : Nat) (o : Word) :
    Local.run prog (p+1) (ready .reset m n w p b x y o) =
      ready .block m n (w+p) 0 b x y o := by
  induction p generalizing w with
  | zero => rfl
  | succ p ih =>
    rw [Local.run]
    change Local.run prog (p+1) (ready .reset m n (w+1) p b x y o) = _
    rw [ih,show w+1+p = w+p.succ by omega]

theorem block (m n w b x y : Nat) (o : Word) :
    Local.run prog (blockTime b w) (ready .block m (n+1) w 0 b x y o) =
      ready .block (m+w) n w 0 b (x+(w+y)) y ((payload b (List.range' x w)).reverse ++ o) := by
  rw [blockTime,Local.add,Local.add prog _ (2*b+3),Local.add prog 1]
  change Local.run prog _ (Local.run prog _ (Local.run prog _ (ready .item m n w 0 b x y o))) = _
  rw [items,Nat.zero_add]
  change Local.run prog (w+1) (Local.run prog (2*b+2) (ready (.scan false false) (m+w) n 0 w b (x+w) y
    ((payload b (List.range' x w)).reverse ++ o))) = _
  rw [pass]
  simp only [Bool.false_eq_true,if_false,rewind,Nat.zero_add,Nat.add_assoc]

theorem split_runs (x n t w : Nat) :
    Blocks.runs x (n+1) t w = List.range' x w ++ Blocks.runs (x+t) n t w := by
  simp only [Blocks.runs,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
    Nat.zero_mul,Nat.add_zero,Nat.succ_mul,Nat.add_assoc]
  simp only [Nat.add_comm _ t]

theorem loop (m n w b x y : Nat) (o : Word) :
    Local.run prog (n*blockTime b w) (ready .block m n w 0 b x y o) =
      ready .block (m+n*w) 0 w 0 b (x+n*(w+y)) y
        ((payload b (Blocks.runs x n (w+y) w)).reverse ++ o) := by
  induction n generalizing x o m with
  | zero => simp [Blocks.runs,payload,Local.run]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,Local.add,block,ih,split_runs]
    simp only [payload,List.flatMap_append,List.reverse_append,List.append_assoc,
      Nat.succ_mul,Nat.add_assoc]
    rw [Nat.add_comm (n*(w+y)),Nat.add_assoc w,Nat.add_comm w (n*w)]

end ATL.Encoding.Listed.Forward.Common.Restricted.Stride
