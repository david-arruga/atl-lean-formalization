import ATL.Encoding.ArrivalLayerRecord

/-! Restore the entire old layer after each action. Accumulate all
new blocks on a single output stack without intermediate concatenation. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack MenuControl

theorem rewind (s l r o : Word) (a : Nat) :
    Local.run prog (l.length+1) (st .rewind s l r o a 0 0) =
      st .choose s [] (push l r) o (a+1) 0 0 := by
  induction l generalizing r with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (l.length+1) (st .rewind s l (b::r) o a 0 0) = _
    rw [ih]
    simp [push,List.append_assoc]

def overhead (ps : List Word) := 2*ps.length + (stream ps).length + 3

theorem action (s o : Word) (ps : List Word) (a : Nat) :
    Local.run prog ((expanded a ps).length + overhead ps)
      (st .choose (true::s) [] (stream ps) o a 0 0) =
      st .choose s [] (stream ps) (push (expanded a ps) o) (a+1) 0 0 := by
  have n : (expanded a ps).length + overhead ps =
      ((expanded a ps).length+2*ps.length + ((stream ps).length+1+1)) + 1 := by
    unfold overhead
    omega
  rw [n,Local.run]
  change Local.run prog _ (st .record s [] (stream ps) o a 0 0) = _
  rw [Local.add,records,Local.run]
  have e : (push (stream ps) []).length = (stream ps).length := by simp [push]
  rw [← e]
  change Local.run prog _ (st .rewind s (push (stream ps) []) [] (push (expanded a ps) o) a 0 0) = _
  rw [rewind]
  simp [push]

def block (ps : List Word) (a n : Nat) :=
  (List.finRange n).flatMap fun j => ps.map (putHeader (a+j.val))

theorem step_block (ps : List Word) (a n : Nat) :
    stream (block ps a (n+1)) = expanded a ps ++ stream (block ps (a+1) n) := by
  simp only [block,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
    Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.succ_add,Nat.add_succ,
    stream,List.flatMap_append,expanded]

theorem actions (s o : Word) (ps : List Word) (a n : Nat) :
    Local.run prog ((stream (block ps a n)).length + n*overhead ps)
      (st .choose (unary n ++ s) [] (stream ps) o a 0 0) =
      st .choose s [] (stream ps) (push (stream (block ps a n)) o) (a+n) 0 0 := by
  induction n generalizing a o with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [step_block,List.length_append,unary,List.cons_append,Nat.succ_mul,
      show ∀ x y z k : Nat, x+y+(z+k) = x+k+(y+z) by intros; omega,
      Local.add,action,ih,push_append,Nat.succ_add]
    rfl

end ATL.Encoding.Listed.Forward.Layer
