import ATL.Complexity.ATSPrintIndexFlat

/-! Exact lengths of the symbols to push for each level. The
counter advances once per candidate, independent of how many
earlier candidates were retained. No address-width computation
is needed while preparing this input bank. -/
namespace ATL.Complexity.ATSPrintIndex.Flat
open Encoding

variable {N k p : Nat}

theorem address_length (i : Fin N) : (address i).length = 16*i.val+8 := by
  simp [address,lastAddress,unary]

def actionSize (xs : List (Fin N)) := (xs.map (fun i => 16*i.val+8)).sum + 4
def playerSize (xs : List (List (Fin N))) := (xs.map actionSize).sum + 2
def rowSize (x : Listed.Row k p N) :=
  4*p+3+((List.finRange k).map (fun i => playerSize (x.moves i))).sum
def tableSize (f : Fin N → Listed.Row k p N) :=
  1+((List.finRange N).map (fun i => rowSize (f i))).sum

theorem action_length (xs : List (Fin N)) : (action xs).length = actionSize xs := by
  simp only [action,actionSize,List.length_append,List.length_flatMap,
    address_length]
  rfl

theorem player_length (xs : List (List (Fin N))) : (player xs).length = playerSize xs := by
  simp only [player,playerSize,List.length_append,List.length_flatMap,
    action_length]
  rfl

theorem label_length (w : Word) : (w.flatMap label).length = 4*w.length := by
  induction w with
  | nil => rfl
  | cons b w h =>
    simp only [List.flatMap_cons,List.length_append,label,List.length_cons,List.length_nil] at h ⊢
    omega

theorem row_length (x : Listed.Row k p N) : (row x).length = rowSize x := by
  rw [row,List.length_append,label_length,Vector.length_toList]
  simp only [rowSize,List.length_append,List.length_flatMap,
    player_length,sep,List.length_cons,List.length_nil]
  omega

theorem table_length (f : Fin N → Listed.Row k p N) :
    (tableInput f).length = tableSize f := by
  simp only [streaming,table,tableSize,List.length_cons,List.length_flatMap,
    row_length]
  omega

/-- Writing in forward order onto a scratch stack requires a single
orientation change. Starting with an empty scratch, popping its bits
onto the destination restores the desired order. -/
def push (w stack : Word) : Word := w.foldl (fun s b => b :: s) stack

theorem push_eq (w stack : Word) : push w stack = w.reverse ++ stack := by
  induction w generalizing stack with
  | nil => rfl
  | cons b w h =>
    change push w (b :: stack) = _
    rw [h,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem forward (f : Fin N → Listed.Row k p N) : push (push (table f) []) [] = tableInput f := by
  rw [push_eq,push_eq,List.append_nil,List.append_nil,List.reverse_reverse,streaming]

end ATL.Complexity.ATSPrintIndex.Flat
