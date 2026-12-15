import ATL.Complexity.RowIteration

/-! No external counter or dispatch by state count. The header is
available on the same tape before and after the entire block. -/
namespace ATL.Complexity.RowBlock
open Encoding Block Skip DecisionSeq TapeReader RowIteration

abbrev reader := follow (BankCopy.machine 2) machine

theorem bound (n : Nat) :
    4*(n+2)^2+n*stepCost n ≤ 50*(n+5)^6 := by
  have high : n*(40*(n+5)^4*(n+2)) ≤ 40*(n+5)^6 := by
    rw [Nat.pow_succ (n+5) 5,Nat.pow_succ (n+5) 4,← Nat.mul_assoc 40,
      ← Nat.mul_assoc 40,Nat.mul_comm n]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have low : (n+5)^2 ≤ (n+5)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold stepCost
  rw [Nat.mul_add n]
  have x : 4*(n+2)^2+n*(4*n+8) ≤ 10*(n+5)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_left_comm n 4]
    omega
  omega

theorem reads (k p q : Positive) (g w : Word) :
    let a := FieldGap.headers k p q ++ g
    Reads reader (a ++ w) a.length (many (RowScan.row k.val p.val q.val) q.val w)
      (50*((a ++ w).length+5)^6) := by
  let a := FieldGap.headers k p q ++ g
  let s := a ++ w
  have room : q.val ≤ s.length := by
    simp only [s,a,List.length_append,FieldGap.size,GameHeaders.consumed]
    omega
  obtain ⟨t,le,cp⟩ := BankStart.states k p q g w
  have runs : Runs s a.length q.val (many (RowScan.row k.val p.val q.val) q.val w) := by
    have eq : q.val = q.val-1+1 := by have := q.property; omega
    have h := run k p q g w (q.val-1) (by rw [← eq]; exact room)
    rw [← eq] at h
    exact h
  obtain ⟨v,l,j,z,x,post⟩ := runs
  have cost := Nat.le_trans (Nat.add_le_add le (Nat.le_trans l
    (Nat.mul_le_mul_right _ room))) (bound s.length)
  have call := pass cp x
  dsimp only
  cases e : many (RowScan.row k.val p.val q.val) q.val w with
  | none =>
    rw [e] at call
    exact ⟨_,cost,_,_,call⟩
  | some r =>
    obtain ⟨head,rfl⟩ := post r e
    rw [e] at call
    obtain ⟨rows,eq⟩ := (RowScan.rows ..).mp e
    let b := ((rowBlock k.val p.val q.val).seq q.val).bits rows
    have split : s = (a ++ b) ++ r := by simp [s,b,eq]
    rw [show j = ((a ++ b).length : Int) by rw [split,List.length_append] at head; omega] at call
    exact TapeReader.success split (by simp [a]) cost call

end ATL.Complexity.RowBlock
