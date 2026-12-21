import ATL.Encoding.ListedProjectUnary

namespace ATL.Encoding.Listed.Wire.Pull.Project.Batch
open Forward Header
variable {k p q : Nat}

theorem length (s : Store) (n i : Nat) (w : Word) :
    drive (n+1) (atPC .length s (putHeader n w) (marks i)) =
      atPC (.transfer .load) s w (marks (i+n)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [show i+n.succ = i.succ+n by omega]
    apply more
    exact ih (i+1)

def beginRow (q : Nat) (w o v : Word) := atPC .start (store q w [] [] [] o 0) v []

def record (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  Layer.chunk (unary r j as)

def recordTime (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  1+((unary r j as).length+1) + fees r j as + 1 + ((directory r as).length+1) + 1

theorem one (r : Row k p q) (j : r.Profile) (as : List (Fin k)) (w o v : Word) :
    drive (recordTime r j as)
        (beginRow q (directory r as ++ w) o (record r j as ++ v)) =
      beginRow q (directory r as ++ w) (push (selected r j as) o) v := by
  let s := store q (directory r as ++ w) [] [] [] o 0
  let x := unary r j as
  have h := length s x.length 0 (x++v)
  rw [Nat.zero_add] at h
  have b : drive 1 (beginRow q (directory r as ++ w) o (record r j as ++ v)) =
      atPC .length s (putHeader x.length (x++v)) [] := by
    change drive 1 (beginRow q _ _ (putHeader x.length x ++ v)) = _
    rw [← putHeader_append]
    generalize x.length = n
    cases n <;> rfl
  have g := join (join b h) (walk r j as w [] o v)
  have f := lift (restore q (directory r as) w [] (push (selected r j as) o) true)
    v [] (.inl rfl)
  refine join (join (join g (t := 1) ?_) f) (t := 1) rfl
  rfl

def records (r : Row k p q) (js : List r.Profile) (as : List (Fin k)) :=
  js.flatMap fun j => record r j as

def result (r : Row k p q) (js : List r.Profile) (as : List (Fin k)) :=
  js.flatMap fun j => selected r j as

def sumTime (r : Row k p q) (js : List r.Profile) (as : List (Fin k)) :=
  (js.map fun j => recordTime r j as).sum

theorem all (r : Row k p q) (js : List r.Profile) (as : List (Fin k)) (w o v : Word) :
    drive (sumTime r js as)
        (beginRow q (directory r as ++ w) o (records r js as ++ v)) =
      beginRow q (directory r as ++ w) (push (result r js as) o) v := by
  induction js generalizing o with
  | nil => rfl
  | cons j js ih =>
    rw [show records r (j::js) as = record r j as ++ records r js as from rfl,
      show result r (j::js) as = selected r j as ++ result r js as from rfl,
      List.append_assoc,push_append]
    exact join (one r j as w o (records r js as ++ v)) (ih _)

theorem order (r : Row k p q) :
    Layer.stream (ActionBits.store r.menus) =
      records r (fullProfiles r.menus) (List.finRange k) := by
  simp only [Layer.stream,ActionBits.store,Path.order,List.flatMap_map]
  rfl

end ATL.Encoding.Listed.Wire.Pull.Project.Batch
