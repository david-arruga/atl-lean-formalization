import ATL.Encoding.ListedProjectReturn

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

open Arithmetic (predDigits number pred_cost pred_value)

def period (xs : List (List (Fin q))) :=
  traverse xs+1 + (xs.length+1) + (indexWidth q+1) + (indexWidth q+1) + ((rest xs).length+1)

def test (xs : List (List (Fin q))) (u w o : Word) (g : Flags) :=
  st (.player true) g (data (rest xs ++ w) [] u.reverse o xs.length 0 0)

def next (xs : List (List (Fin q))) (u w o : Word) (g : Flags) :=
  let b := common xs u.reverse
  let v := write u.reverse o b
  let t := hit g b
  if (predDigits u).2.1 then
    st .start (close t) (data w [] (predDigits u).1.reverse v xs.length 0 0)
  else test xs (predDigits u).1 w v t

theorem round (xs : List (List (Fin q))) (u w o : Word) (g : Flags)
    (len : u.length = indexWidth q) :
    drive (period xs) (test xs u w o g) = next xs u w o g := by
  let b := common xs u.reverse
  let a := push (rest xs) []
  let s := data w a u.reverse o xs.length 0 0
  have h := group xs u.reverse w [] o 0 g true (by simp [len])
  rw [Nat.zero_add,Bool.true_and] at h
  have r := reset s 0 xs.length g b
  rw [Nat.zero_add] at r
  have e := emit s u.reverse [] o g b
  rw [List.length_reverse,len,show push u.reverse [] = u by simp [push]] at e
  let d := data w a [] (write u.reverse o b) xs.length 0 0
  have t := sub d u [] (hit g b) true
  simp only [if_true,len] at t
  have z := rewind (data w a (predDigits u).1.reverse (write u.reverse o b) xs.length 0 0)
    a w (hit g b) (predDigits u).2.1
  rw [show a.length = (rest xs).length by simp [a,push],
    show push a w = rest xs ++ w by simp [a,push]] at z
  have y := join (join (join h r) e) t
  simp only [push,List.append_nil] at y
  have f := join y z
  unfold next
  cases v : (predDigits u).2.1 <;> rw [v] at f <;> exact f

theorem cap (xs : List (List (Fin q))) :
    period xs ≤ 5*(rest xs).length + 2*indexWidth q + 5 := by
  have := traversal xs
  unfold period
  omega

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
