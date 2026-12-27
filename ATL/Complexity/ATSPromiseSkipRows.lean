import ATL.Complexity.ATSPromiseSkipActions

/-! The two outer loops. A row charges its control overhead to
its nonempty label vector. A menu pays for its own counter restore. -/
namespace ATL.Complexity.ATSPromise.Skip
open Encoding Listed ATSStack ATSPrintIndex
set_option maxHeartbeats 800000
variable {k p q : Nat}

def choices (xs : List (Wire.Menu q)) := xs.flatMap (Wire.menu q).bits

theorem menus (s : Q) (xs : List (Wire.Menu q)) (w : Word) (r p b : Nat) :
    (scanner s).Path (pos .menus (choices xs ++ w) r p xs.length 0 0 (indexWidth q) 0 b)
      (5*(choices xs).length+b+2) (pos .rows w r p (b+xs.length) 0 0 (indexWidth q) 0 0) := by
  induction xs generalizing b with
  | nil =>
    have u : (scanner s).Path (pos .menus w r p 0 0 0 (indexWidth q) 0 b)
        1 (pos .rewind w r p 0 0 0 (indexWidth q) 0 b) := .step rfl
    have v := rewind s w r p 0 0 0 (indexWidth q) 0 b
    rw [Nat.zero_add] at v
    exact (u.trans v).mono (by simp [choices]; omega)
  | cons x xs ih =>
    let v := choices xs ++ w
    let u := proposals x.val ++ v
    have e : choices (x::xs) = (Field.dest q).list.list.bits x.val ++ choices xs :=
      List.flatMap_cons
    have h : (scanner s).Path
        (pos .menus (putHeader x.val.length u) r p (xs.length+1) 0 0 (indexWidth q) 0 b)
        1 (pos .count (putHeader x.val.length u) r p xs.length 0 0 (indexWidth q) 0 (b+1)) :=
      .step (congrArg (State.mk Q.count) (by funext j; cases j <;> rfl))
    have f := count s u r p xs.length 0 0 (indexWidth q) 0 (b+1) x.val.length
    rw [Nat.zero_add] at f
    rw [e,List.append_assoc,form,List.length_cons,show b+(xs.length+1) = b+1+xs.length by omega]
    exact (((h.trans f).trans (actions s x.val v r p xs.length (b+1))).trans (ih _)).mono (by
      rw [List.length_append,length]
      unfold proposals
      omega)

def moves (x : Listed.Row k p q) : List (Wire.Menu q) :=
  (List.finRange k).map fun i => ⟨x.moves i,x.positive i⟩

theorem row (hp : 0 < p) (x : Listed.Row k p q) :
    (Wire.row k p q hp).bits x = x.labels.toList ++ choices (moves x) := by
  unfold choices moves
  rw [List.flatMap_map]
  rfl

def lines (hp : 0 < p) (xs : List (Listed.Row k p q)) := xs.flatMap (Wire.row k p q hp).bits

theorem rows (hp : 0 < p) (xs : List (Listed.Row k p q)) (w : Word) :
    (scanner .rows).Path (pos .rows (lines hp xs ++ w) xs.length p k 0 0 (indexWidth q) 0 0)
      (8*(lines hp xs).length+1) (pos .done w 0 p k 0 0 (indexWidth q) 0 0) := by
  induction xs with
  | nil => exact .step rfl
  | cons x xs ih =>
    let v := lines hp xs ++ w
    let u := choices (moves x) ++ v
    have e : lines hp (x::xs) = x.labels.toList ++ (choices (moves x) ++ lines hp xs) := by
      unfold lines
      rw [List.flatMap_cons,row,List.append_assoc]
    have h : (scanner .rows).Path
        (pos .rows (x.labels.toList ++ u) (xs.length+1) p k 0 0 (indexWidth q) 0 0)
        1 (pos .labels (x.labels.toList ++ u) xs.length p k 0 0 (indexWidth q) 0 0) :=
      .step (congrArg (State.mk Q.labels) (by funext j; cases j <;> rfl))
    have f := labels .rows x.labels.toList u xs.length k 0 0 (indexWidth q) 0 0
    have g := reset .rows u xs.length 0 k 0 0 (indexWidth q) p 0
    have m := menus .rows (moves x) v xs.length p 0
    have l : (moves x).length = k := by simp [moves]
    rw [l,Nat.zero_add] at m
    rw [Vector.length_toList,Nat.zero_add] at f
    rw [Nat.zero_add] at g
    rw [e,List.append_assoc,List.append_assoc,List.length_cons]
    exact ((((h.trans f).trans g).trans m).trans ih).mono (by
      rw [List.length_append,List.length_append,Vector.length_toList]
      omega)

end ATL.Complexity.ATSPromise.Skip
