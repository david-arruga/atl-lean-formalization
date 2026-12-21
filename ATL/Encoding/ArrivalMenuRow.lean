import ATL.Encoding.ArrivalMenuGroup

/-! Composition over the original dense unary menu fields.
The player number advances once after each complete group. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags
variable {k : Nat}

def time (xs : List Item) (a : Nat) (d : Menus k) :=
  ((List.finRange k).map fun j => groupTime xs (a+j.val) (d j).val).sum

def bits (xs : List Item) (a : Nat) (d : Menus k) :=
  (List.finRange k).flatMap fun j => group xs (a+j.val) (d j).val

def input (d : Menus k) := (Block.positive.seq k).bits d

theorem input_step (d : Menus (k+1)) :
    input d = putHeader (d 0).val (input (tailMenus d)) := by
  simp only [input,Block.seq_bits,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
    Block.positive,← putHeader_append,List.nil_append]
  rfl

theorem menus (xs : List Item) (a w : Nat) (d : Menus k) (s o : Word)
    (ok : ∀ x ∈ xs, x.2.length = w) :
    let c := Tape.stream xs
    run (time xs a d) (readMenu (input d ++ s) c w a 0 o) =
      readMenu s c w (a+k) 0 (push (bits xs a d) o) := by
  induction k generalizing a o with
  | zero => rfl
  | succ k ih =>
    have t : time xs a d = groupTime xs a (d 0).val + time xs (a+1) (tailMenus d) := by
      simp only [time,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,
        Function.comp_def,Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.succ_add,Nat.add_succ]
      rfl
    have b : bits xs a d = group xs a (d 0).val ++ bits xs (a+1) (tailMenus d) := by
      simp only [bits,List.finRange_succ,List.flatMap_cons,List.flatMap_map,
        Fin.val_zero,Nat.add_zero,Fin.val_succ,Nat.succ_add,Nat.add_succ]
      rfl
    dsimp only
    rw [t,b,input_step,← putHeader_append,add,player _ _ _ _ _ _ ok,ih,push_append,Nat.succ_add]
    rfl

theorem exact_bits (xs : List Item) (d : Menus k) :
    bits xs 0 d = ((List.finRange k).map (proposals d xs)).flatMap menu := by
  simp only [bits,group,output,List.flatMap_map,proposals,menu,List.length_map,
    List.length_finRange,Nat.zero_add]

theorem total (xs : List Item) (a : Nat) (d : Menus k) (ne : xs ≠ []) :
    time xs a d ≤ choices d * (17*Tape.passed xs) := by
  rw [time,choices]
  generalize List.finRange k = js
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    apply Nat.add_le_add _ ih
    have b := bound xs (a+j.val) 0 (d j).val ne
    have p := Nat.le_mul_of_pos_right (d j).val (Head.nonempty_cost xs ne)
    have h := (d j).property
    rw [groupTime,Nat.mul_left_comm _ 17]
    rw [Nat.mul_left_comm _ 13] at b
    omega

end ATL.Encoding.Listed.Forward.MenuControl
