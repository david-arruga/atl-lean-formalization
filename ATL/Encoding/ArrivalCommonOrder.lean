import ATL.Encoding.ArrivalCommonWriter

/-! Restore increasing key order by streaming every completed row onto
the accumulated prefix, then turning the whole buffer once. -/
namespace ATL.Encoding.Listed.Forward.Common.Writer
open Stack
variable {k p u : Nat}

def atRow (q : PC) (k p u n : Nat) (s y o : Word) : Local.State PC :=
  ⟨q,inject (unary n) o (Scanner.boundary k p u 0 s y).store⟩

theorem collect (k p u n : Nat) (x s o : Word) :
    Local.run prog (x.length+1) (atRow .collect k p u n s x o) =
      atRow .dispatch k p u n s [] (x.reverse ++ o) := by
  induction x generalizing o with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,Local.run,List.reverse_cons,List.append_assoc]
    exact ih (b::o)

theorem turn (k p u : Nat) (x s o : Word) :
    Local.run prog x.length (atRow .reverse k p u 0 s o x) =
      atRow .reverse k p u 0 s (x.reverse ++ o) [] := by
  induction x generalizing o with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,Local.run,List.reverse_cons,List.append_assoc]
    exact ih (b::o)

def perRow (r : Row k p u) :=
  1 + (Scanner.rowTime r + 1) + 1 + ((Scanner.compact r).length+1)

theorem dispatch (r : Row k p u) (n : Nat) (s o : Word) :
    Local.run prog (perRow r)
      (atRow .dispatch k p u (n+1) (Scanner.ordinary r ++ s) [] o) =
      atRow .dispatch k p u n s [] ((Scanner.compact r).reverse ++ o) := by
  rw [perRow,Local.add,Local.add prog (1+_),Local.add prog 1,
    show Local.run prog 1 (atRow .dispatch k p u (n+1) (Scanner.ordinary r ++ s) [] o) =
      embed n o (Scanner.boundary k p u 1 (Scanner.ordinary r ++ s) []) by rfl,call]
  exact collect k p u n (Scanner.compact r) s o

def many (rs : List (Row k p u)) := (rs.map perRow).sum + 1

theorem ordered (rs : List (Row k p u)) (s o : Word) :
    Local.run prog (many rs)
      (atRow .dispatch k p u rs.length (rs.flatMap Scanner.ordinary ++ s) [] o) =
      atRow .reverse k p u 0 s [] ((rs.flatMap Scanner.compact).reverse ++ o) := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    rw [many,List.map_cons,List.sum_cons,Nat.add_assoc,← many,Local.add,
      List.length_cons,List.flatMap_cons,List.append_assoc,dispatch,ih,
      List.flatMap_cons,List.reverse_append,List.append_assoc]

theorem many_le (rs : List (Row k p u)) :
    many rs ≤ 11 * (rs.flatMap Scanner.ordinary).length + 17 * rs.length + 1 := by
  induction rs with
  | nil => simp [many]
  | cons r rs ih =>
    have := Scanner.row_le r
    have := Scanner.compact_le r
    rw [many,List.map_cons,List.sum_cons,Nat.add_assoc,← many,List.flatMap_cons,
      List.length_append,List.length_cons,perRow]
    omega

theorem output_le (rs : List (Row k p u)) :
    (rs.flatMap Scanner.compact).length ≤ (rs.flatMap Scanner.ordinary).length + rs.length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have := Scanner.compact_le r
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

end ATL.Encoding.Listed.Forward.Common.Writer
