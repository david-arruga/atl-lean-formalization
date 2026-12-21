import ATL.Encoding.ListedProjectCodes

namespace ATL.Encoding.Listed.Wire.Pull.Project.Resolve
open Forward Stack
variable {k p q : Nat}

open Arithmetic (number predDigits pred_cost pred_value)

def tally (g : Flags) : List Word → Flags
  | [] => g
  | _::xs => tally (hit g true) xs

def complete (k q : Nat) (w o : Word) (g : Flags) (xs : List Word) :=
  st .start (close (tally g xs)) (data w [] (marks (indexWidth q)) (push xs.flatten o) k 0 0)

theorem take_eq (xs : List (List (Fin q))) (u w o : Word) (g : Flags) (v : List Word) :
    complete xs.length q w o g (take xs u v) =
      complete xs.length q w (write u o (common xs u)) (hit g (common xs u)) v := by
  unfold take
  cases h : common xs u
  · rfl
  · simp only [complete,if_true,tally,List.flatten_cons,push_append,write]

theorem descend (xs : List (List (Fin q))) (u w o : Word) (g : Flags) (n : Nat)
    (len : u.length = indexWidth q) (val : number u = n) :
    drive ((n+1)*period xs) (test xs u w o g) =
      complete xs.length q w o g (winners xs (n+1)) := by
  induction n generalizing u o g with
  | zero =>
    rw [Nat.one_mul,round _ _ _ _ _ len,winners,← val,representation u len,take_eq]
    rw [next,if_pos ((pred_value u).1.mpr val),wrap u val,len,reverse_marks,val,winners]
    rfl
  | succ n ih =>
    have pos : 0 < number u := by omega
    have e := (pred_value u).2 pos
    rw [val,Nat.succ_sub_one] at e
    have h := ih (predDigits u).1 (write u.reverse o (common xs u.reverse))
      (hit g (common xs u.reverse)) ((pred_cost u).1.trans len) e
    have a := round xs u w o g len
    rw [next,if_neg (mt (pred_value u).1.mp (Nat.ne_of_gt pos))] at a
    rw [Nat.succ_mul,Nat.add_comm,winners,
      show word q (n+1) = u.reverse by rw [← val,representation u len],take_eq]
    exact join a h

theorem all (xs : List (List (Fin q))) (w o : Word) (g : Flags) :
    drive (2^indexWidth q * period xs)
      (st (.player true) g (data (rest xs ++ w) [] (marks (indexWidth q)) o xs.length 0 0)) =
    complete xs.length q w o g (hits xs) := by
  have t := descend xs (marks (indexWidth q)) w o g _ (by simp [marks]) rfl
  rw [ones,test,reverse_marks] at t
  exact t

end ATL.Encoding.Listed.Wire.Pull.Project.Resolve
