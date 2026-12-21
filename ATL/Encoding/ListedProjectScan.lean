import ATL.Encoding.ListedProjectProposal

namespace ATL.Encoding.Listed.Wire.Pull.Project
open Arithmetic

open Selection
variable {q : Nat}

def store (q : Nat) (w a r u o : Word) (n : Nat) : Store :=
  ⟨w,a,r,u,[],marks n,[],marks (indexWidth q),[],o⟩

def push (x a : Word) := x.reverse ++ a

theorem push_append (x y a : Word) : push (x++y) a = push y (push x a) := by
  simp [push,List.append_assoc]

def rest (xs : List (List (Fin q))) := xs.flatMap field

def traverse (xs : List (List (Fin q))) := (xs.map fun x => fieldTime x + 1).sum

theorem skip (xs : List (List (Fin q))) (w a r u o : Word) :
    Steps (.slot true,store q (rest xs ++ w) a r u o xs.length) (traverse xs + 1)
      (.clear true,store q w (push (rest xs) a) r u o 0) := by
  induction xs generalizing a with
  | nil => exact .more rfl (.refl _)
  | cons x xs ih =>
    rw [show rest (x::xs) = field x ++ rest xs from rfl,List.append_assoc,push_append,
      show traverse (x::xs) + 1 = fieldTime x + (traverse xs + 1) + 1 by
        simp only [traverse,List.map_cons,List.sum_cons]; omega]
    exact .more rfl ((proposal (store q (rest xs ++ w) a r u o xs.length) x true false).join
      (ih (push (field x) a)))

def cost (xs : List (List (Fin q))) (u : Word) :=
  traverse xs + 2*(seek xs u).2.1 + 2*(seek xs u).2.2 + 1

def found (xs : List (List (Fin q))) (u : Word) := decide (number u < xs.length)

def output (xs : List (List (Fin q))) (u o : Word) :=
  if found xs u then push (field (seek xs u).1.1) o else o

theorem scan (xs : List (List (Fin q))) (w a r u o : Word) :
    ∃ v, v.length = u.length ∧
      Steps (.slot false,store q (rest xs ++ w) a r u o xs.length) (cost xs u)
        (.clear (found xs u),store q w (push (rest xs) a) r v (output xs u o) 0) := by
  induction xs generalizing u a with
  | nil =>
    simp only [cost,traverse,List.map_nil,List.sum_nil,seek,output,found,List.length_nil,
      Nat.not_lt_zero,decide_false,Bool.false_eq_true,if_false]
    exact ⟨u,rfl,.more rfl (.refl _)⟩
  | cons x xs ih =>
    rw [show rest (x::xs) = field x ++ rest xs from rfl,List.append_assoc,push_append]
    let s := store q (field x ++ (rest xs ++ w)) a r u o xs.length
    have d := countdown s u
    dsimp only at d
    have e : traverse (x::xs) = fieldTime x + 1 + traverse xs := rfl
    have hp := pred_cost u
    cases b : (predDigits u).2.1 with
    | true =>
      have f : found (x::xs) u = true := by simp [found,(pred_value u).1.mp b]
      have t : cost (x::xs) u = 2*(predDigits u).2.2+2 +
          (fieldTime x + (traverse xs+1)) + 1 := by
        simp only [cost,seek,b,if_true,e]; omega
      rw [b] at d
      rw [t,output,f,if_pos rfl,seek,if_pos b]
      refine ⟨_,hp.1,.more rfl (d.join ?_)⟩
      exact (proposal (store q (rest xs ++ w) a r (predDigits u).1 o xs.length) x true true).join
        (skip xs w (push (field x) a) r (predDigits u).1 (push (field x) o))
    | false =>
      have pos : 0 < number u := Nat.pos_of_ne_zero (mt (pred_value u).1.mpr (by simp [b]))
      have f : found (x::xs) u = found xs (predDigits u).1 := by
        simp only [found,List.length_cons,(pred_value u).2 pos]
        apply decide_eq_decide.mpr; omega
      have t : cost (x::xs) u = 2*(predDigits u).2.2+2 +
          (fieldTime x + cost xs (predDigits u).1) + 1 := by
        simp only [cost,seek,b,Bool.false_eq_true,if_false,e]; omega
      rw [b] at d
      simp only [t,output,f,seek,b,Bool.false_eq_true,if_false]
      obtain ⟨v,len,h⟩ := ih (push (field x) a) (predDigits u).1
      refine ⟨v,len.trans hp.1,.more rfl (d.join ?_)⟩
      exact (proposal (store q (rest xs ++ w) a r (predDigits u).1 o xs.length) x false false).join h

end ATL.Encoding.Listed.Wire.Pull.Project
