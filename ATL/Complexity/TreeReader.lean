import ATL.Complexity.TreeCycle

/-! A full formula check on the augmented tape. The initial negative
region is blank. The first push requests a single tree. -/
namespace ATL.Complexity.TreeReader
open Encoding Block DecisionLink DecisionSeq TreeCycle TokenCall

abbrev machine := follow BankPush.machine (follow loop endCheck)

theorem step_bound (n : Nat) : step n ≤ 40*(n+3)^4 := by
  have high : AtomReader.cost n * (n+3) ≤ 22*(n+3)^4 := by
    rw [AtomReader.cost,Nat.pow_succ (n+3) 3,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have low : (n+3)^1 ≤ (n+3)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at low
  unfold step TokenMachine.ticks cost
  omega

theorem bound (n : Nat) : 2*n+3+((n+1)*step n+1) ≤ 42*(n+3)^5 := by
  have high : (n+1)*step n ≤ 40*(n+3)^5 := by
    rw [Nat.pow_succ (n+3) 4,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul (step_bound n) (by omega)
  have low : (n+3)^1 ≤ (n+3)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at low
  omega

theorem finish {s : Word} {i j n : Nat} {b : Bool} (h : Result s i j n b) :
    ∃ t ≤ n*step s.length+1, ∃ l v,
      Call (follow loop endCheck) i (RowBank.supplied j s) t b l v ∧
      (b = true → l = s.length ∧ v = Machine.initialTape s) := by
  obtain ⟨t,le,ans,l,v,p,a⟩ := h
  cases ans with
  | false =>
    have e : b = false := a
    subst b
    exact ⟨_,by omega,l,v,fail _ p,by simp⟩
  | true => exact ⟨_,by omega,l,v,pass p a.1,a.2⟩

theorem reads (k p : Positive) (g w : Word) :
    let a := headWord k p g []
    let s := a ++ w
    ∃ t ≤ 42*(s.length+3)^5, ∃ l v,
      Call machine a.length (Machine.initialTape s) t (TreeScan.valid k.val p.val w) l v ∧
        (TreeScan.valid k.val p.val w = true → l = s.length ∧ v = Machine.initialTape s) := by
  let a := headWord k p g []
  let s := a ++ w
  have len : s.length = a.length+w.length := List.length_append
  have x := iterate k p g w 0 (s.length+1) (by simp) (by omega)
  obtain ⟨t,le,l,v,y,post⟩ := finish x
  have z := BankPush.push 0 a w
  rw [BankStart.empty] at z
  have e : TreeScan.run k.val p.val (s.length+1) 1 w = TreeScan.valid k.val p.val w := by
    apply Bool.eq_iff_iff.mpr
    rw [TreeScan.valid,TreeScan.correct (by omega),TreeScan.correct (by omega)]
  rw [e] at y post
  exact ⟨_,Nat.le_trans (Nat.add_le_add (show 2*(0+a.length)+3 ≤ 2*s.length+3 by omega) le)
    (bound s.length),l,v,pass z y,post⟩

end ATL.Complexity.TreeReader
