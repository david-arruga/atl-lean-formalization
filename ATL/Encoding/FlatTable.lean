import ATL.Encoding.ProfileRank

/-! Address a field directly in the original successor stream.
This module is used only after whole-word validation. -/
namespace ATL.Encoding.FlatTable
open ProfileRank Block

variable {k q p : Nat}

def offset (q : Nat) (d : Menus k) (j : Joint d) := accumulate d j 0 * indexWidth q

def lookup (q : Nat) (d : Menus k) (w : Word) (j : Joint d) :=
  (readIndex q (w.drop (offset q d j))).map Prod.fst

theorem in_range (q : Nat) (d : Menus k) (j : Joint d) :
    offset q d j + indexWidth q ≤ entries d * indexWidth q := by
  rw [offset,from_zero,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (below d j)

/-- Any suffix after the table is harmless. No successful query depends
on a default index, including in the last slot of a one-state table. -/
theorem lookup_eq (d : Menus k) (f : Joint d → Fin q) (w : Word) (j : Joint d) :
    lookup q d ((tableBlock q d).bits f ++ w) j = some (f j) := by
  obtain ⟨a,b,e,h⟩ := position d j
  let field := fun i => putIndex (f i) []
  have len : (a.flatMap field).length = offset q d j := by
    rw [length_fixed a field (indexWidth q) (by intro i; simp [field,putIndex_length]),
      h,offset,from_zero]
  rw [lookup,tableBlock_order,e,List.flatMap_append,List.flatMap_cons]
  change ((readIndex q (((a.flatMap field ++ (field j ++ b.flatMap field)) ++ w).drop
    (offset q d j))).map Prod.fst) = _
  rw [← len,List.append_assoc,List.drop_left,List.append_assoc]
  unfold field
  rw [← putIndex_append,List.nil_append,readIndex_putIndex]
  rfl

def row (start : Fin q) (k p : Nat) (w : Word) : Option (GameRow k p q × Word) := do
  let (v,t) ← readMask p w
  let (d,u) ← (positive.seq k).read t
  if fits d (u.length / indexWidth q) then
    let dest := fun j => (lookup q d u j).getD start
    some (⟨v,d,dest⟩,u.drop (entries d * indexWidth q))
  else none

theorem row_eq (start : Fin q) (y : GameRow k p q) (w : Word) :
    row start k p (y.bits ++ w) = some (y,w) := by
  rcases y with ⟨v,d,f⟩
  have fit : fits d ((((tableBlock q d).bits f) ++ w).length / indexWidth q) = true := by
    rw [rowCapacity,List.length_append,tableBlock_length]
    exact Nat.le_add_right ..
  have dest : (fun j => (lookup q d ((tableBlock q d).bits f ++ w) j).getD start) = f := by
    funext j
    rw [lookup_eq]; rfl
  have drop : ((tableBlock q d).bits f ++ w).drop (entries d * indexWidth q) = w := by
    rw [← tableBlock_length d f,List.drop_left]
  simp only [row,GameRow.bits,List.append_assoc,readMask_append,roundTrip,bind,Option.bind_some,
    fit,if_true,dest,drop]

end ATL.Encoding.FlatTable
