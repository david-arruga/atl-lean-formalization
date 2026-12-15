import ATL.Complexity.PairShift

/-! Move the linear pair counter within one circular time slice. -/
namespace ATL.Complexity.PairRotate
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop PairShift

variable {n a k c m j H : Nat} {w : Word} {t : Tape}

def pair (h : Fin H) (i : Circular.Index H) := Circular.width H * h.val + i.val

theorem room (h : Fin H) (i : Circular.Index H) :
    pair h i < ChallengeRows.count H := by
  have le := Nat.mul_le_mul_left (Circular.width H) h.isLt
  rw [Nat.mul_succ,Nat.mul_comm _ H] at le
  unfold pair ChallengeRows.count
  omega

theorem residue (h : Fin H) (i : Circular.Index H) :
    pair h i % Circular.width H = i.val := by
  rw [pair,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

def left (k : Nat) := Control.branch (Residue.program k) (fun edge =>
  if edge then PairShift.add k 4 3 else Decrement.dec 1)

def right (k : Nat) := PairShift.seq (PairShift.add k 0 1)
  (Control.branch (Residue.program k) (fun edge =>
    if edge then minusWidth k else pureFlag true))

theorem left_run (h : Fin (deadline k w.length)) (i : Circular.Index (deadline k w.length))
    (s : Bank c k w t (pair h i))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Effect c k w (left k) t (pair h (Circular.left i)) := by
  have test := Residue.run s cap
  rw [residue] at test
  have fit := Nat.lt_trans (room h (Circular.left i)) (PairLimit.fits_count cap)
  by_cases zero : i.val = 0
  · have eq : pair h (Circular.left i) = pair h i + 4*deadline k w.length + 3 := by
      unfold pair
      rw [Circular.left_val,if_pos zero]
      unfold Circular.width
      omega
    rw [eq] at fit ⊢
    rw [decide_eq_true zero] at test
    obtain ⟨u,f,go,b,F⟩ := plus s 4 3 fit
    refine ⟨u,f,?_,b,F⟩
    unfold left
    exact branch _ test go
  · have eq : pair h (Circular.left i) = pair h i - 1 := by
      unfold pair
      rw [Circular.left_val,if_neg zero]
      omega
    rw [eq]
    rw [decide_eq_false zero] at test
    obtain ⟨u,f,go,b,F⟩ := down s (by unfold pair; omega)
    refine ⟨u,f,?_,b,F⟩
    unfold left
    exact branch _ test go

theorem right_run (h : Fin (deadline k w.length)) (i : Circular.Index (deadline k w.length))
    (s : Bank c k w t (pair h i))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Effect c k w (right k) t (pair h (Circular.right i)) := by
  let W := Circular.width (deadline k w.length)
  have fit : pair h i + 1 < 2^widthAt c w :=
    Nat.lt_of_le_of_lt (room h i) (PairLimit.fits_count cap)
  have inc : Effect c k w (PairShift.add k 0 1) t (pair h i + 1) := by
    have e := plus s 0 1 (by rwa [Nat.zero_mul,Nat.add_zero])
    rwa [Nat.zero_mul,Nat.add_zero] at e
  apply inc.thenDo
  intro u b
  have test := Residue.run b cap
  have mod : (pair h i + 1) % W = (i.val+1) % W := by
    rw [pair,Nat.add_assoc,Nat.mul_add_mod]
  rw [mod] at test
  by_cases hit : i.val+1 = W
  · have eq : pair h (Circular.right i) = pair h i + 1 - W := by
      unfold pair
      rw [Circular.right_val,if_pos hit]
      omega
    rw [eq]
    rw [hit,Nat.mod_self,decide_eq_true (rfl : (0 : Nat) = 0)] at test
    obtain ⟨v,f,go,bank,F⟩ := minus b cap (show W ≤ pair h i + 1 by unfold pair; omega)
    exact ⟨v,f,branch _ test go,bank,F⟩
  · have eq : pair h (Circular.right i) = pair h i + 1 := by
      unfold pair
      rw [Circular.right_val,if_neg hit,Nat.add_assoc]
    have lt : i.val+1 < W := by have : i.val < W := i.isLt; omega
    rw [eq]
    rw [Nat.mod_eq_of_lt lt,decide_eq_false (by omega : i.val+1 ≠ 0)] at test
    exact ⟨u,true,branch _ test (quiet (pure_exec true (Nat.le_refl _))),b,fun _ _ _ => rfl⟩

end ATL.Complexity.PairRotate
