import ATL.Encoding.ListedProjectExpandRow

namespace ATL.Encoding.Listed.Wire.Pull.Project.Expand
open Forward Stack
variable {k p q : Nat}
open Engine (Deck waitOp)
open Feed (idleAux)

open Arithmetic (predDigits pred_cost pred_value number)

def period (e : Nat) (r : Row k p q) := e+1+(e+1)+scanTime r

def walk (e : Nat) (rs : List (Row k p q)) := (rs.map (period e)).sum

def dir (rs : List (Row k p q)) := rs.flatMap rowBits

theorem visit (r : Row k p q) (a : Feed.Aux Word) (w v l o : Word) :
    let b := (predDigits v).2.1
    run (period v.length r) (.borrow true,deck k p q a (rowBits r ++ w) v l o) =
      (if b then .erase else .borrow true,
        deck k p q a w (predDigits v).1 (push (rowBits r) l) (Resolve.write (rowBits r) o b)) := by
  exact join (countdown (deck k p q a (rowBits r ++ w) v l o) v)
    (scan r _ a w (predDigits v).1 l o)

theorem seek (rs : List (Row k p q)) (r : Row k p q) (a : Feed.Aux Word) (w v l o : Word)
    (hv : number v = rs.length) :
    ∃ z, z.length = v.length ∧
      run (walk v.length (rs++[r]))
        (.borrow true,deck k p q a (dir (rs++[r]) ++ w) v l o) =
        (.erase,deck k p q a w z (push (dir (rs++[r])) l) (push (rowBits r) o)) := by
  induction rs generalizing v l with
  | nil =>
    have t := visit r a w v l o
    dsimp only at t
    rw [if_pos ((pred_value v).1.mpr hv),Resolve.write,if_pos ((pred_value v).1.mpr hv)] at t
    refine ⟨_,(pred_cost v).1,?_⟩
    simp only [List.nil_append,walk,List.map_singleton,List.sum_singleton,dir,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact t
  | cons x rs ih =>
    have pos : 0 < number v := by rw [hv,List.length_cons]; omega
    have e := (pred_value v).2 pos
    rw [hv,List.length_cons,Nat.succ_sub_one] at e
    obtain ⟨z,g,h⟩ := ih (predDigits v).1 (push (rowBits x) l) e
    rw [(pred_cost v).1] at h
    have t := visit x a (dir (rs++[r]) ++ w) v l o
    dsimp only at t
    have b := mt (pred_value v).1.mp (Nat.ne_of_gt pos)
    rw [if_neg b,Resolve.write,if_neg b] at t
    refine ⟨z,g.trans (pred_cost v).1,?_⟩
    rw [List.cons_append,show dir (x::(rs++[r])) = rowBits x ++ dir (rs++[r]) from rfl,
      List.append_assoc,push_append]
    exact join t h

theorem restoreDir (rs : List (Row k p q)) (r : Row k p q) (a : Feed.Aux Word) (w v o : Word)
    (hv : number v = rs.length) :
    let xs := rs++[r]
    run (walk v.length xs+(v.length+1)+((dir xs).length+1))
        (.borrow true,deck k p q a (dir xs ++ w) v [] o) =
      (.next,deck k p q a (dir xs ++ w) [] [] (push (rowBits r) o)) := by
  dsimp only
  obtain ⟨z,g,h⟩ := seek rs r a w v [] o hv
  let l := push (dir (rs++[r])) []
  let s := deck k p q a w [] l (push (rowBits r) o)
  have f := erase s z
  rw [g] at f
  have t := rewind s (push (dir (rs++[r])) []) w
  rw [Model.length,show push (push (dir (rs++[r])) []) w = dir (rs++[r]) ++ w by simp [push]] at t
  exact join (join h f) t

end ATL.Encoding.Listed.Wire.Pull.Project.Expand
