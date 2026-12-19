import ATL.Encoding.ListedRequestWidths

namespace ATL.Encoding.Listed.Wire.Pull.Path
open Schedule

abbrev Spine := List Nat
variable {k : Nat} {d : Menus k}

def encodeJoint (j : Joint d) : Spine := (List.finRange k).map fun i => (j i).val

theorem size (j : Joint d) : (encodeJoint j).length = k := by simp [encodeJoint]

theorem head_step {m : Menus (k+1)} (a : Fin (m 0).val) (j : Joint (tailMenus m)) :
    encodeJoint (joinMove (d := m) a j) = a.val :: encodeJoint j := by
  simp [encodeJoint,List.finRange_succ,joinMove,Function.comp_def]
  exact ⟨rfl,fun _ => rfl⟩

/-- Count visited action cells. A missing position has no value. -/
def seek : Spine → Nat → Option Nat × Nat
  | [], _ => (none,0)
  | a :: _, 0 => (some a,1)
  | _ :: xs, i+1 =>
    let t := seek xs i
    (t.1,t.2+1)

theorem seek_eq (xs : Spine) (i : Nat) :
    seek xs i = (xs[i]?,min xs.length (i+1)) := by
  induction xs generalizing i with
  | nil => simp [seek]
  | cons a xs ih =>
    cases i with
    | zero => simp [seek]
    | succ i =>
      simp only [seek,ih,List.getElem?_cons_succ,List.length_cons]
      congr 1; omega

theorem lookup (j : Joint d) (i : Fin k) :
    seek (encodeJoint j) i.val = (some (j i).val,i.val+1) := by
  rw [seek_eq,size,Nat.min_eq_right i.isLt]
  simp [encodeJoint,i.isLt]
  rw [List.getElem_finRange]; rfl

theorem outside (j : Joint d) (n : Nat) (h : k ≤ n) :
    seek (encodeJoint j) n = (none,k) := by
  rw [seek_eq,List.getElem?_eq_none (by rw [size]; exact h),size,Nat.min_eq_left (by omega)]

theorem distinct (a b : Joint d) (e : encodeJoint a = encodeJoint b) : a = b := by
  funext i
  have t := lookup a i
  rw [e,lookup] at t
  exact Fin.ext (Option.some.inj (congrArg Prod.fst t.symm))

end ATL.Encoding.Listed.Wire.Pull.Path
