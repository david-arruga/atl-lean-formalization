import ATL.Complexity.SATProfileReset

/-! Address a field relative to the left guard. The first cell after
the unary prefix is a separator when the digit is maximal. -/
namespace ATL.Complexity.SATProfileAddress
open SATProfileStrip TapeView

def addr (l : Strip) (w j : Nat) := l.length+1+j*(w+1)

theorem drop (w j : Nat) (ds : List Nat) (ok : ∀ d ∈ ds, d ≤ w) (le : j ≤ ds.length) :
    (body w ds).drop (j*(w+1)) = body w (ds.drop j) := by
  induction j generalizing ds with
  | zero => simp
  | succ j ih =>
    cases ds with
    | nil => simp at le
    | cons d ds =>
      rw [List.forall_mem_cons] at ok
      have len : (field w d).length = w := by simp [field,bits]; omega
      rw [Nat.succ_mul,Nat.add_comm,← List.drop_drop,body,List.drop_succ_cons,
        show (field w d ++ body w ds).drop w = body w ds by simpa only [len] using List.drop_left (l₁ := field w d) (l₂ := body w ds),List.drop_succ_cons]
      exact ih ds ok.2 (by simpa using le)

theorem lookup (l r : Strip) (w j k : Nat) (ds : List Nat)
    (ok : ∀ d ∈ ds, d ≤ w) (le : j ≤ ds.length) :
    frame l r w ds (↑(addr l w j+k : Nat)) =
      (body w (ds.drop j) ++ .blank :: r)[k]?.getD .blank := by
  simp only [frame,tape,not_false_eq_true,Int.toNat_natCast,
    if_neg,show ¬ (↑(addr l w j+k : Nat) : Int) < 0 by omega]
  rw [List.getElem?_append_right (by simp [addr]; omega),List.length_reverse,
    show addr l w j+k-l.length = (j*(w+1)+k)+1 by unfold addr; omega,
    List.getElem?_cons_succ,← List.getElem?_drop]
  have h : j*(w+1) ≤ (body w ds).length := by
    rw [size _ _ ok]
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_succ _)
  rw [List.drop_append_of_le_length h,drop w j ds ok le]

theorem marker (l r : Strip) (w j : Nat) (ds : List Nat)
    (ok : ∀ d ∈ ds, d ≤ w) (le : j ≤ ds.length) :
    frame l r w ds (addr l w j) = sep := by
  have e := lookup l r w j 0 ds ok le
  rw [Nat.add_zero] at e
  rw [e]
  cases ds.drop j <;> rfl

theorem cell (l r : Strip) (w j k d : Nat) (ds : List Nat)
    (ok : ∀ u ∈ ds, u ≤ w) (hit : ds[j]? = some d) (lt : k < w) :
    frame l r w ds (↑(addr l w j+1+k : Nat)) = .input (decide (k < d)) := by
  obtain ⟨le,_⟩ := List.getElem?_eq_some_iff.mp hit
  have e : ds.drop j = d :: ds.drop (j+1) := by
    rw [List.drop_eq_getElem_cons le,← Option.some.inj (hit.symm.trans (List.getElem?_eq_getElem le))]
  rw [Nat.add_assoc,lookup l r w j (1+k) ds ok (by omega),e,body,List.cons_append,
    Nat.add_comm 1 k,List.getElem?_cons_succ,field,List.append_assoc,List.append_assoc]
  by_cases h : k < d
  · rw [List.getElem?_append_left (by simpa [bits] using h),decide_eq_true h]
    simp [bits,h]
  · rw [List.getElem?_append_right (by simp [bits]; omega),decide_eq_false h,
      List.getElem?_append_left (by simp [bits]; omega)]
    simp [bits,show k-d < w-d by omega]

end ATL.Complexity.SATProfileAddress
