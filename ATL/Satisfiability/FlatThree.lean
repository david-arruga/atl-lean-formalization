import ATL.Satisfiability.FlatSize

/-! Three explicit Boolean blocks. The last valuation supplies only the complement of the universal prefix. Either of the two inner blocks may be empty. -/
namespace ATL.Flat
open Formula
variable {k n : Nat} {S : Type}
variable {r t : Nat}

def universal (r t : Nat) (i : Fin (r+t)) := i.val < r

def union (y : Fin r → Bool) (z : Fin t → Bool) (i : Fin (r+t)) :=
  if e : i.val < r then y ⟨i.val,e⟩ else z ⟨i.val-r,by omega⟩

def three (r t : Nat) (B : Form n (r+t)) :=
  ∃ x : Fin n → Bool, ∀ y : Fin r → Bool, ∃ z : Fin t → Bool,
    eval (valuation (fun i => x i = true) (fun i => union y z i = true)) B

theorem split (B : Form n (r+t)) : three r t B ↔ sentence (universal r t) B := by
  classical
  constructor
  · rintro ⟨x,g⟩
    refine ⟨fun i => x i = true,fun y => ?_⟩
    obtain ⟨z,e⟩ := g (fun i => decide (y (i.castAdd t)))
    refine ⟨_,fun i h => ?_,e⟩
    change i.val < r at h
    rw [union,dif_pos h,decide_eq_true_eq]
    rfl
  · rintro ⟨x,g⟩
    refine ⟨fun i => decide (x i),fun y => ?_⟩
    obtain ⟨w,h,e⟩ := g (fun i => if a : i.val < r then y ⟨i.val,a⟩ = true else False)
    let z := fun i : Fin t => decide (w (Fin.natAdd r i))
    have u : (fun i => union y z i = true) = w := by
      funext i
      unfold union
      split
      · rename_i d
        exact propext (by simpa only [dif_pos d] using (h i d).symm)
      · unfold z
        rw [decide_eq_true_eq]
        apply congrArg w
        apply Fin.ext
        simp
        omega
    exact ⟨z,by simpa only [u,decide_eq_true_eq] using e⟩

theorem three_iff (pos : 0 < r+t) (B : Form n (r+t)) (b : propOnly B) :
    three r t B ↔ (reduce (universal r t) B).TightSatisfiable :=
  (split B).trans (equivalence pos b)

end ATL.Flat
