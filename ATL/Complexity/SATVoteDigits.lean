import ATL.Complexity.SATVoteSlots

/-! Least significant player first. Each index produces exactly n digits. -/
namespace ATL.Complexity.SATVoteDigits
open Encoding TypeElimination.Voting
variable {n m k : Nat}

def digits (k : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i => i % k :: digits k n (i / k)

def values (j : Fin n → Fin k) := (List.finRange n).map fun a => (j a).val

theorem decode (hk : 0 < k) (i : Fin (k^n)) :
    digits k n i.val = values (MoveTable.profileOfIndex hk i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,values,List.finRange_succ,List.map_cons,List.map_map]
    exact congrArg (List.cons _) (ih ⟨i.val / k,(Nat.div_lt_iff_lt_mul hk).mpr
      (by simpa [Nat.pow_succ] using i.isLt)⟩)

theorem read (j : Fin n → Fin k) (a : Fin n) : (values j)[a.val]? = some (j a).val := by
  rw [values,List.getElem?_map,List.getElem?_eq_getElem (by simp : a.val < (List.finRange n).length)]
  simp

theorem complete (hk : 0 < k) (j : Fin n → Fin k) :
    digits k n (MoveTable.childIndex j).val = values j := by
  rw [decode hk,MoveTable.profile_index]

theorem distinct (hk : 0 < k) (i j : Fin (k^n))
    (h : digits k n i.val = digits k n j.val) : i = j := by
  rw [decode hk,decode hk] at h
  have eq : MoveTable.profileOfIndex hk i = MoveTable.profileOfIndex hk j := by
    funext a
    apply Fin.ext
    simpa only [read,Option.some.injEq] using congrArg (fun l : List Nat => l[a.val]?) h
  exact (MoveTable.index_profile hk i).symm.trans
    ((congrArg MoveTable.childIndex eq).trans (MoveTable.index_profile hk j))

def total (m : Nat) (ds : List Nat) :=
  (ds.map fun d => if d < m+m then d-m else 0).sum

theorem sum (j : Digits n m) : total m (values j) = MoveTable.vote m m j := by
  rw [total,values,List.map_map]
  rfl

theorem bound {w : Word} {x : FormulaInput} (ok : SATInput.parse w = some x) :
    let s := (slots x.tree).length
    (s+s+1)^x.players ≤ 2^(2*w.length) := by
  have h := SATMatching.profiles x.tree
  rw [Nat.mul_assoc,Nat.mul_comm _ x.players] at h
  simp only [Nat.two_mul] at h ⊢
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by have := SATInput.size ok; omega))

end ATL.Complexity.SATVoteDigits
