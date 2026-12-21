import ATL.Encoding.ArrivalLayerAction

/-! Discard the old layer, transfer the new one and advance to the next
earlier player. A following menu starts with zero in reversed order. -/
namespace ATL.Encoding.Listed.Forward.Layer
open Stack MenuControl

theorem clear (s r o : Word) (n : Nat) :
    Local.run prog (n+1) (st .clear s [] r o n 0 0) = st .erase s [] r o 0 0 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem erase (s r o : Word) :
    Local.run prog (r.length+1) (st .erase s [] r o 0 0 0) = st .swap s [] [] o 0 0 0 := by
  induction r with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem swap (s r o : Word) :
    Local.run prog (o.length+1) (st .swap s [] r o 0 0 0) =
      st .next s [] (push o r) [] 0 0 0 := by
  induction o generalizing r with
  | nil => rfl
  | cons b o ih =>
    rw [List.length_cons,Local.run]
    change Local.run prog (o.length+1) (st .swap s [] (b::r) o 0 0 0) = _
    rw [ih]
    simp [push,List.append_assoc]

def cost (ps : List Word) (n : Nat) :=
  2*(stream (block ps 0 n)).length + n*overhead ps + n + (stream ps).length + 5

theorem layer (ps : List Word) (n : Nat) (s : Word) (h : s.head? ≠ some true) :
    Local.run prog (cost ps n)
      (st .next (false::(unary n ++ s)) [] (stream ps) [] 0 0 0) =
      st .next s [] (stream (block ps 0 n)) [] 0 0 0 := by
  let z := stream (block ps 0 n)
  have e : cost ps n = ((z.length+n*overhead ps) +
      ((n+1 + ((stream ps).length+1 + (z.length+1))) + 1)) + 1 := by
    unfold cost z
    omega
  have stop : Local.step prog (st .choose s [] (stream ps) (push z []) n 0 0) =
      st .clear s [] (stream ps) (push z []) n 0 0 := by
    cases s with
    | nil => rfl
    | cons b s => cases b <;> first | rfl | exact False.elim (h rfl)
  rw [e,Local.run]
  change Local.run prog _ (st .choose (unary n ++ s) [] (stream ps) [] 0 0 0) = _
  rw [Local.add,actions,Nat.zero_add,Local.run,stop,Local.add,clear,Local.add,erase]
  have len : (push z []).length = z.length := by simp [push]
  rw [← len,swap]
  simp [push,z]

end ATL.Encoding.Listed.Forward.Layer
