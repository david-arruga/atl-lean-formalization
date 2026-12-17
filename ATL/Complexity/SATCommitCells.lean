import ATL.Complexity.SATSnapshot

/-! During commit the head moves toward the delimiter. Cells at
indices below the cursor still carry both bits. The remaining suffix
already stores the new vector. -/
namespace ATL.Complexity.SATCommitCells
open Encoding SATCanvas SATTypeBits SATSnapshot

def stage (v d : Word) (k : Nat) : Ink := fun i =>
  if i ≤ -4 then
    let j := (-4-i).toNat
    if j < k then bank v d i else bits d i
  else .blank

theorem full (v d : Word) (len : d.length = v.length) :
    stage v d d.length = bank v d := by
  funext i
  simp only [stage]
  split
  · rename_i h
    split
    · rfl
    · rename_i ge
      have le : d.length ≤ (-4-i).toNat := by omega
      rw [bits,bank,if_pos h,if_pos h,digit,List.getElem?_eq_none le,
        List.getElem?_eq_none (by omega : v.length ≤ (-4-i).toNat)]
      rfl
  · rename_i h; rw [bank,if_neg h]

theorem done (v d : Word) : stage v d 0 = bits d := by
  funext i
  simp only [stage,Nat.not_lt_zero,if_false]
  split
  · rfl
  · rename_i h; rw [bits,if_neg h]

theorem current (v d : Word) (k : Nat) (len : d.length = v.length) (lt : k < d.length) :
    stage v d (k+1) (cell k) = pair (v[k]'(by omega)) d[k] := by
  rw [stage,if_pos (by unfold cell; omega)]
  simp only [show (-4-cell k).toNat = k by unfold cell; omega,if_pos (Nat.lt_succ_self _)]
  exact processed v d k (Nat.le_of_eq len) lt

theorem step (v d : Word) (k : Nat) (lt : k < d.length) :
    put (stage v d (k+1)) (cell k) (.input d[k]) = stage v d k := by
  funext i
  unfold put
  split
  · subst i
    rw [stage,if_pos (by unfold cell; omega)]
    simp only [show (-4-cell k).toNat = k by unfold cell; omega,if_neg (Nat.lt_irrefl _)]
    exact (SATTypeBits.get d k lt).symm
  · rename_i ne
    unfold cell at ne
    simp only [stage]
    split
    · rename_i le
      split <;> split <;> first | rfl | omega
    · rfl

end ATL.Complexity.SATCommitCells
