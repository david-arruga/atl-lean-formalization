import ATL.Encoding.ListedProjectTape

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

variable {k p q : Nat}
open Header Selection Schedule

def code (n : Nat) := pack (build n).digits.reverse

def charge (xs : List (List (Fin q))) (n : Nat) :=
  2*(build n).digits.length+1 + time xs (build n).digits

theorem dispatch (xs : List (List (Fin q))) (i : Fin xs.length) (w a r o : Word) :
    Steps (.load,store q (menuBits xs ++ w) a (code i.val ++ r) [] o 0)
      (charge xs i.val)
      (.load,store q w (push (menuBits xs) a) r [] (push (field (xs.get i)) o) 0) := by
  have h := load (store q (menuBits xs ++ w) a r [] o 0) (build i.val).digits.reverse r []
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h
  have t := project xs w a r (build i.val).digits o
  simp only [output_eq,found,value_build,i.isLt,decide_true,if_true,pick_spec] at t
  exact h.join t

def directory (r : Row k p q) (as : List (Fin k)) :=
  as.flatMap fun a => menuBits (r.moves a)

def stream (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  as.flatMap fun a => code (j a).val

def elapsed (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  (as.map fun a => charge (r.moves a) (j a).val).sum

def selected (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  (r.select j as).1.flatMap field

theorem segment (r : Row k p q) (j : r.Profile) (as : List (Fin k)) (w a z o : Word) :
    Steps (.load,store q (directory r as ++ w) a (stream r j as ++ z) [] o 0)
      (elapsed r j as)
      (.load,store q w (push (directory r as) a) z [] (push (selected r j as) o) 0) := by
  induction as generalizing a o with
  | nil => exact .refl _
  | cons i as ih =>
    have e : selected r j (i::as) = field ((r.moves i).get (j i)) ++ selected r j as := by
      simp only [selected,Row.select_spec,List.map_cons,List.flatMap_cons]
    rw [show directory r (i::as) = menuBits (r.moves i) ++ directory r as from rfl,
      show stream r j (i::as) = code (j i).val ++ stream r j as from rfl,e,
      List.append_assoc,List.append_assoc,push_append,push_append]
    exact (dispatch (r.moves i) (j i) (directory r as ++ w) a (stream r j as ++ z) o).join
      (ih _ _)

def ticks (r : Row k p q) (j : r.Profile) (as : List (Fin k)) :=
  2*(elapsed r j as + 1 + ((directory r as).length+1))

theorem cursor (r : Row k p q) (j : r.Profile) (as : List (Fin k)) (w o : Word) :
    First (.load,store q (directory r as ++ w) [] (stream r j as) [] o 0)
      (ticks r j as) true
      (store q (directory r as ++ w) [] [] [] (push (selected r j as) o) 0) := by
  have h := segment r j as w [] [] o
  rw [List.append_nil] at h
  exact physical ((h.join (.more rfl (.refl _))).join (restore q (directory r as) w [] _ true))

theorem erasure (r : Row k p q) (j : r.Profile) (as : List (Fin k)) (tag : Fin k → Log) :
    let x := Path.walk .cursor (model r tag) as (Path.remaining .cursor j as)
    x.1.1 = r.select j as ∧ x.1.2 = as.flatMap tag ∧ x.2 = as.length ∧
    x.1.1.1.flatMap field = selected r j as := by
  simp only [Path.walk_eq,Schedule.select_eq,selected]
  simp
  induction as <;> simp_all [Path.visits,Path.price,Nat.add_comm]

theorem native (r : Row k p q) (hp : 0 < p) :
    (row k p q hp).bits r = r.labels.toList ++ directory r (List.finRange k) := rfl

end ATL.Encoding.Listed.Wire.Pull.Project
