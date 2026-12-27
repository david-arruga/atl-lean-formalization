import ATL.Complexity.ATSPrintIndexHalf

/-! Complete writer trace. The maximum valid index controls how
many times to halve, with one mandatory initial round. Reading
the low digits in push order places the most significant bit
first on the resulting stack. -/
namespace ATL.Complexity.ATSPrintIndex
open Encoding ATSStack

theorem digits (n i x y : Nat) (tail : Word) (le : y ≤ x) :
    ∃ w : Word, w.length = x.log2+1 ∧ IndexOrder.value w = y ∧
      Route (cfg (.halfLimit false) (unary n) (unary i) x y 0 0 tail)
        (12*x+4) (ready (.done true) n i (w ++ tail)) := by
  induction x using Nat.strongRecOn generalizing y tail with
  | ind x ih =>
    have p := divide n i x y tail
    by_cases h : x/2 = 0
    · have l : y/2 = 0 := by omega
      rw [h,l] at p
      refine ⟨[low y],?_,?_,p.mono (by omega)⟩
      · rw [Nat.log2_def,if_neg (by omega)]
        rfl
      · have d := decompose y
        rw [l] at d
        simpa [IndexOrder.value] using d
    · rw [finish,if_neg h] at p
      have c := copy false n i 0 0 (x/2) (y/2) (low y :: tail) (by omega)
      simp only [keep,Bool.false_eq_true,if_false,Nat.add_zero,Nat.zero_add] at c
      obtain ⟨w,len,val,r⟩ := ih (x/2) (by omega) (y/2) (low y :: tail) (by omega)
      refine ⟨w ++ [low y],?_,?_,?_⟩
      · rw [List.length_append,len,Nat.log2_def x,if_pos (by omega)]
        rfl
      · rw [IndexOrder.snoc,val,decompose]
      · rw [List.append_assoc,List.singleton_append]
        exact ((p.trans c).trans r).mono (by omega)

/-- On return both unary inputs are restored, all four work stacks
are empty and the exact fixed-width field precedes the original suffix. -/
theorem write {N : Nat} (i : Fin N) (tail : Word) :
    Route (ready .start N i.val tail) (14*N)
      (ready (.done true) N i.val (putIndex i tail)) := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    have le : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have p := setup n i.val tail le
    obtain ⟨w,l,val,h⟩ := digits (n+1) i.val n i.val tail le
    have e : w = putIndex i [] := IndexOrder.unique _ _
      (by rw [l,putIndex_length]; rfl) (val.trans (IndexOrder.index i).symm)
    rw [e,← putIndex_append,List.nil_append] at h
    exact (p.trans h).mono (by omega)

theorem path {N : Nat} (i : Fin N) (tail : Word) :
    program.Path (ready .start N i.val tail) (14*N)
      (ready (.done true) N i.val (putIndex i tail)) := (write i tail).path

theorem first_halt {N : Nat} (i : Fin N) (tail : Word) :
    ∃ t ≤ 14*N, program.runFrom (ready .start N i.val tail) t =
      ready (.done true) N i.val (putIndex i tail) ∧
      ∀ s < t, program.answer (program.runFrom (ready .start N i.val tail) s).control = none :=
  write i tail

end ATL.Complexity.ATSPrintIndex
