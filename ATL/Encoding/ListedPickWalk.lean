import ATL.Encoding.ListedRadixCharge

namespace ATL.Encoding.Listed.Wire.Pull.Selection
open Schedule
variable {k p q : Nat} {d : Menus k}

/-- Replay only the additional counter charge along the action cursor. -/
def cursor (read : Read k p q) : List (Fin k) → Path.Spine → Nat
  | [], _ => 0
  | a :: xs, s =>
    let v := Path.take .cursor a s
    (lookup (read a).1.2.val v.1).2 + cursor read xs v.2.1

def joint (j : Joint d) := ((List.finRange k).map fun a => price (j a).val).sum

theorem cursor_eq (r : Row k p q) (tag : Fin k → Log) (j : r.Profile)
    (xs : List (Fin k)) :
    cursor (model r tag) xs (Path.remaining .cursor j xs) =
      (xs.map fun a => price (j a).val).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [cursor,Path.take_ok,List.map_cons,List.sum_cons,ih]
    exact congrArg (· + _) (exact_price (r.moves a) _ (j a).isLt)

theorem one (r : Row k p q) (tag : Fin k → Log) (j : r.Profile) :
    cursor (model r tag) (List.finRange k) (Path.encodeJoint j) = joint j :=
  cursor_eq r tag j _

def row (read : Read k p q) :=
  ((Radix.prepare read).product.items.map (cursor read (List.finRange k))).sum

theorem row_eq (r : Row k p q) (tag : Fin k → Log) :
    row (model r tag) = ((fullProfiles r.menus).map joint).sum := by
  rw [row,(Radix.ready _).1,Radix.measured_sizes,Path.order,List.map_map]
  simp only [Function.comp_def,one]

theorem tags (r : Row k p q) (a b : Fin k → Log) :
    row (model r a) = row (model r b) := by rw [row_eq,row_eq]

end ATL.Encoding.Listed.Wire.Pull.Selection
