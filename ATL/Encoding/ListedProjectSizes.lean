import ATL.Encoding.ListedProjectPrepare

namespace ATL.Encoding.Listed.Wire.Pull.Project.Prep
open Forward Header
variable {k p q : Nat}

def fee (xs : List (List (Fin q))) := xs.length+1 + (traverse xs+1+1) + 1

theorem single (xs : List (List (Fin q))) (w a o v : Word) (n : Nat) :
    drive (fee xs)
      (atPC (.fetch .load) (store q (menuBits xs ++ w) a [] [] o 0) v (marks (n+1))) =
      atPC (.fetch .load) (store q w (push (menuBits xs) a) [] [] o 0)
        (push (putHeader xs.length []) v) (marks n) := by
  rw [menuBits,List.append_assoc,push_append,← putHeader_append,List.nil_append]
  have h := header (q := q) xs.length 0 (rest xs ++ w) a o v (marks n)
  rw [Nat.zero_add] at h
  have t := (skip xs w (push (putHeader xs.length []) a) [] [] o).join
    (clear (store q w (push (rest xs) (push (putHeader xs.length []) a)) [] [] o 0) [] true)
  apply more
  exact join h (lift t _ _ (.inr rfl))

def dense (r : Row k p q) (as : List (Fin k)) :=
  as.flatMap fun i => putHeader (r.moves i).length []

def fees (r : Row k p q) (as : List (Fin k)) :=
  (as.map fun i => fee (r.moves i)).sum

theorem walk (r : Row k p q) (as : List (Fin k)) (w a o v : Word) :
    drive (fees r as)
      (atPC (.fetch .load) (store q (directory r as ++ w) a [] [] o 0) v (marks as.length)) =
      atPC (.fetch .load) (store q w (push (directory r as) a) [] [] o 0) (push (dense r as) v) [] := by
  induction as generalizing a v with
  | nil => rfl
  | cons i as ih =>
    rw [show directory r (i::as) = menuBits (r.moves i) ++ directory r as from rfl,
      show dense r (i::as) = putHeader (r.moves i).length [] ++ dense r as from rfl,
      List.append_assoc,push_append,push_append]
    exact join (single (r.moves i) (directory r as ++ w) a o v as.length) (ih _ _)

theorem exactInput (r : Row k p q) :
    dense r (List.finRange k) = MenuControl.input r.menus := by
  rw [MenuControl.input,Block.seq_bits]
  rfl

theorem flip (s : Store) (a w : Word) :
    drive a.length (atPC (.fetch (.done true)) {s with actions := w} a []) =
      atPC (.fetch (.done true)) {s with actions := push a w} [] [] := by
  induction a generalizing w with
  | nil => rfl
  | cons b a ih =>
    rw [show b::a = [b]++a from rfl,push_append]
    apply more
    exact ih (b::w)

end ATL.Encoding.Listed.Wire.Pull.Project.Prep
