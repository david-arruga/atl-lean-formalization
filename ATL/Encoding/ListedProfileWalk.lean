import ATL.Encoding.ListedPickCharge
import ATL.Encoding.ListedProfileBuild

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

inductive Walk where
  | restart
  | cursor
  deriving Repr, DecidableEq

variable {k p q : Nat}

def price (m : Walk) (i : Fin k) := match m with
  | .restart => i.val+1
  | .cursor => 1

def visits (m : Walk) (xs : List (Fin k)) := (xs.map (price m)).sum

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem double_triangle (n : Nat) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem restart_cost (k : Nat) : visits .restart (List.finRange k) = triangle k := by
  have shift {n : Nat} (xs : List (Fin n)) :
      visits .restart (xs.map Fin.succ) = visits .restart xs + xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      unfold visits at *
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,price,Fin.val_succ]
      omega
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.finRange_succ,triangle]
    change 1 + visits .restart ((List.finRange k).map Fin.succ) = _
    rw [shift,ih,List.length_finRange]; omega

theorem cursor_cost (k : Nat) : visits .cursor (List.finRange k) = k := by
  change ((List.finRange k).map (fun _ => 1 : Fin k → Nat)).sum = k
  simp [List.map_const',List.sum_replicate_nat]

def take (m : Walk) (i : Fin k) (s : Spine) : Nat × Spine × Nat :=
  match m with
  | .restart =>
    let t := seek s i.val
    (t.1.getD 0,s,t.2)
  | .cursor =>
    match s with
    | [] => (0,[],0)
    | x :: r => (x,r,1)

def remaining (m : Walk) {d : Menus k} (j : Joint d) (xs : List (Fin k)) : Spine :=
  match m with
  | .restart => encodeJoint j
  | .cursor => xs.map fun i => (j i).val

theorem take_ok (m : Walk) {d : Menus k} (j : Joint d) (i : Fin k) (xs : List (Fin k)) :
    take m i (remaining m j (i :: xs)) = ((j i).val,remaining m j xs,price m i) := by
  cases m with
  | restart => simp [take,remaining,lookup,price]
  | cursor => rfl

def walk (m : Walk) (read : Read k p q) :
    List (Fin k) → Spine → ((List (List (Fin q)) × Nat) × Log) × Nat
  | [], _ => ((([],1),[]),0)
  | a :: xs, s =>
    let v := take m a s
    let cell := read a
    let x := (Selection.lookup cell.1.2.val v.1).1
    let rest := walk m read xs v.2.1
    (((x.1 :: rest.1.1.1,x.2 + rest.1.1.2 + 1),cell.2 ++ rest.1.2),v.2.2 + rest.2)

theorem walk_eq (m : Walk) (read : Read k p q) {d : Menus k} (j : Joint d)
    (xs : List (Fin k)) :
    walk m read xs (remaining m j xs) =
      (Schedule.select read (fun a => (j a).val) xs,visits m xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [walk,take_ok]
    simp only [Selection.lookup_eq,ih,Schedule.select,visits,List.map_cons,List.sum_cons]

def per (m : Walk) (k : Nat) := match m with
  | .restart => triangle k
  | .cursor => k

theorem select_eq (m : Walk) (read : Read k p q) {d : Menus k} (j : Joint d) :
    walk m read (List.finRange k) (encodeJoint j) =
      (Schedule.select read (fun a => (j a).val) (List.finRange k),per m k) := by
  have e := walk_eq m read j (List.finRange k)
  cases m
  · rw [restart_cost] at e; exact e
  · rw [cursor_cost] at e; exact e

end ATL.Encoding.Listed.Wire.Pull.Path
