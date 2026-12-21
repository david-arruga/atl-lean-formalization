import ATL.Encoding.RelationNumeral

namespace ATL.Encoding.Listed.Relation.VM.Numeral
open Forward Stack Complexity.IndexOrder

variable (w o : Word) (d u n : Nat)

theorem emit :
    Local.run prog (n+1) (st .emit w d u n 0 o []) =
      st .rewind w d u 0 0 ((putHeader n []).reverse ++ o) [] := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [putHeader,List.reverse_cons,List.append_assoc]
    exact ih (true::o)

theorem rewind :
    Local.run prog (u+1) (st .rewind w d u 0 0 o []) =
      st .next w (d+u) 0 0 0 o [] := by
  induction u generalizing d with
  | zero => rfl
  | succ u ih =>
    rw [show d+u.succ = d+1+u by omega]
    exact ih (d+1)

theorem flip (l : Word) :
    Local.run prog o.length (st .flip [] d 0 0 0 o l) =
      st .flip [] d 0 0 0 [] (o.reverse ++ l) := by
  induction o generalizing l with
  | nil => rfl
  | cons b o ih =>
    rw [List.reverse_cons,List.append_assoc,List.length_cons]
    exact ih (b::l)

variable {q : Nat}

def cost (i : Fin q) := price (putIndex i []) 0 + 1 + (i.val+1) + (indexWidth q+1) + 1

def next (q : Nat) (w o : Word) := st .next w (indexWidth q) 0 0 0 o []

theorem indexRun (i : Fin q) :
    Local.run prog (cost i) (next q (putIndex i [] ++ w) o) =
      next q w ((putHeader i.val []).reverse ++ o) := by
  have a := field w 0 0 o (putIndex i [])
  have h : (putIndex i []).length = indexWidth q := by simp [putIndex_length]
  have e : val (putIndex i []) 0 = i.val := index i
  rw [h,e,Nat.zero_add] at a
  have b : Local.step prog (next q (putIndex i [] ++ w) o) =
      st .read (putIndex i [] ++ w) (indexWidth q) 0 0 0 o [] := by
    cases t : putIndex i [] with
    | nil => rw [t] at h; have := indexWidth_pos q; simp at h; omega
    | cons => rfl
  rw [cost,Local.run,b,Local.add,Local.add prog _ (i.val+1),Local.add prog (price (putIndex i []) 0) 1,a]
  change Local.run prog _ (Local.run prog _ (st .emit w 0 (indexWidth q) i.val 0 o [])) = _
  rw [emit,rewind,Nat.zero_add]
  rfl

theorem costBound (i : Fin q) :
    cost i + (putHeader i.val []).length ≤ 6*q+4*indexWidth q+1 := by
  have g := charge 0 (putIndex i [])
  have e : val (putIndex i []) 0 = i.val := index i
  rw [e,putIndex_length] at g
  rw [cost,putHeader_length]
  simp only [List.length_nil] at *
  omega

end ATL.Encoding.Listed.Relation.VM.Numeral
