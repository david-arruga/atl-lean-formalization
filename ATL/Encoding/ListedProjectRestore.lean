import ATL.Encoding.ListedProjectSizes

namespace ATL.Encoding.Listed.Wire.Pull.Project.Prep
open Forward Header
variable {k p q : Nat}

def boot (k q : Nat) (w o : Word) :=
  atPC (.fetch .load) (store q w [] [] [] o 0) [] (marks k)

def finish (r : Row k p q) (w o : Word) :=
  atPC .done (store q (Batch.menus r ++ w) [] (MenuControl.input r.menus) [] o 0) [] []

def duration (r : Row k p q) :=
  fees r (List.finRange k) + 1 + ((Batch.menus r).length+1) +
    (MenuControl.input r.menus).length + 1

theorem first (r : Row k p q) (w o : Word) :
    let a := boot k q (Batch.menus r ++ w) o
    drive (duration r) a = finish r w o ∧
    ∀ n, prog.final (drive n a).pc = true ↔ duration r ≤ n := by
  have h := walk r (List.finRange k) w [] o []
  rw [List.length_finRange,exactInput] at h
  have e := lift (restore q (Batch.menus r) w [] o true)
    (push (MenuControl.input r.menus) []) [] (.inl rfl)
  let s := store q (Batch.menus r ++ w) [] [] [] o 0
  have b := flip s (push (MenuControl.input r.menus) []) []
  have f (x : Word) : push (push x []) [] = x := by simp [push]
  rw [f,show (push (MenuControl.input r.menus) []).length = (MenuControl.input r.menus).length
    by simp [push]] at b
  have a : drive 1 (atPC (.fetch .load) (store q w (push (Batch.menus r) []) [] [] o 0)
      (push (MenuControl.input r.menus) []) []) =
    embed (.rewind true,store q w (push (Batch.menus r) []) [] [] o 0)
      (push (MenuControl.input r.menus) []) [] := rfl
  exact Forward.Local.halt prog (join (join (join h a) e) b) rfl rfl rfl

theorem subtotal (r : Row k p q) (as : List (Fin k)) :
    fees r as + (dense r as).length ≤ 5*(directory r as).length := by
  induction as with
  | nil => exact Nat.le_refl _
  | cons i as ih =>
    have := traversal (r.moves i)
    unfold fees dense directory at *
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,List.length_append,fee,menuBits,
      putHeader_length,List.length_nil] at *
    omega

theorem bound (r : Row k p q) : duration r ≤ 6*(Batch.menus r).length + 3 := by
  have e := subtotal r (List.finRange k)
  rw [exactInput] at e
  unfold duration Batch.menus
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Prep
