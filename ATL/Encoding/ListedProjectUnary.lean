import ATL.Encoding.ListedProjectIncrement

namespace ATL.Encoding.Listed.Wire.Pull.Project.Batch
open Forward Header
variable {k p q : Nat}

def fee (xs : List (List (Fin q))) (i : Nat) :=
  additions 0 i + time xs (build i).digits

theorem single (xs : List (List (Fin q))) (i : Fin xs.length) (w a o r : Word) (j : Nat) :
    drive (fee xs i.val)
      (atPC (.transfer .load) (store q (menuBits xs ++ w) a [] [] o 0)
        (putHeader i.val r) (marks (i.val+1+j))) =
      atPC (.transfer .load) (store q w (push (menuBits xs) a) [] []
        (push (field (xs.get i)) o) 0) r (marks j) := by
  have h := increase (store q (menuBits xs ++ w) a [] [] o 0) 0 i.val r j
  rw [Nat.zero_add] at h
  have t := project xs w a [] (build i.val).digits o
  simp only [output_eq,found,value_build,i.isLt,decide_true,if_true,pick_spec] at t
  exact join h (lift t r (marks j) (.inr rfl))

def unary (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  ActionBits.pack (as.map fun a => (j a).val)

def fees (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  (as.map fun a => fee (r.moves a) (j a).val).sum

theorem walk (r : Row k p q) (j : r.Profile) (as : List (Fin k)) (w a o v : Word) :
    drive (fees r j as)
      (atPC (.transfer .load) (store q (directory r as ++ w) a [] [] o 0)
        (unary r j as ++ v) (marks (unary r j as).length)) =
      atPC (.transfer .load)
        (store q w (push (directory r as) a) [] [] (push (selected r j as) o) 0) v [] := by
  induction as generalizing a o with
  | nil => rfl
  | cons i as ih =>
    have e : selected r j (i::as) = field ((r.moves i).get (j i)) ++ selected r j as := by
      simp only [selected,Row.select_spec,List.map_cons,List.flatMap_cons]
    rw [show directory r (i::as) = menuBits (r.moves i) ++ directory r as from rfl,
      show unary r j (i::as) = putHeader (j i).val (unary r j as) from rfl,e,
      List.append_assoc,push_append,push_append,← putHeader_append,putHeader_length]
    exact join (single (r.moves i) (j i) (directory r as ++ w) a o
      (unary r j as ++ v) (unary r j as).length) (ih _ _)

end ATL.Encoding.Listed.Wire.Pull.Project.Batch
