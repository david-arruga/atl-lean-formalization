import ATL.Complexity.SATRankIndex

/-! Drop unmarked positions from the rank count. The remaining
constructor marks are traversed from right to left. -/
namespace ATL.Complexity.SATRankPrefix
open Encoding SATRankOrder SATSlotSite RemainingMarks SATSite

variable (x : FormulaInput)
local notation "src" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem marked_hit {i : Nat} (h : hit x i = true) : Mark x i := by
  rcases Bool.or_eq_true_iff.mp h with e|e <;> exact marked x i (legal x i _ e).1

theorem pending (i : Nat) (le : i ≤ B) :
    Pending src i ((SATIndex.positions x).reverse.filter (· < i)) := by
  have p := SATMarks.pending x
  refine ⟨p.stop,fun k l u => p.dense k l (by omega),?_,?_,?_⟩
  · intro k l u
    rw [p.exactMarks k l (by omega)]
    constructor
    · rintro ⟨j,h,rfl⟩
      exact ⟨j,List.mem_filter.mpr ⟨h,by simp; omega⟩,rfl⟩
    · rintro ⟨j,h,rfl⟩
      exact ⟨j,(List.mem_filter.mp h).1,rfl⟩
  · intro j h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · exact List.pairwise_filter.mpr (p.ordered.imp (fun e _ _ => e))

theorem gap (j i : Nat) (le : j ≤ i) (h : ∀ k, j ≤ k → k < i → ¬Mark x k) :
    rank x i = rank x j := by
  induction i with
  | zero => rw [show j = 0 by omega]
  | succ i ih =>
    by_cases e : j = i+1
    · rw [e]
    have no : hit x i = false := Bool.eq_false_iff.mpr fun a => h i (by omega) (by omega) (marked_hit x a)
    rw [SATRankIndex.succ,no,ih (by omega) (fun k a b => h k a (by omega))]
    rfl

theorem count (i : Nat) (js : List Nat) (p : Pending src i js) :
    rank x i = (js.filter (hit x)).length := by
  induction js generalizing i with
  | nil =>
    apply gap x 0 i (by omega)
    intro k _ u m
    simpa using (p.exactMarks k (by omega) (by omega)).mp m
  | cons j js ih =>
    obtain ⟨_,tail,lt⟩ := RemainingMarks.step p
    have e : rank x i = rank x (j+1) := by
      apply gap x _ _ lt
      intro k a b m
      obtain ⟨l,h,eq⟩ := (p.exactMarks k (by omega) (by omega)).mp m
      rcases List.mem_cons.mp h with rfl|mem
      · omega
      · have := tail.below l mem; omega
    rw [e,SATRankIndex.succ,ih j tail,List.filter_cons]
    cases hit x j <;> simp

end ATL.Complexity.SATRankPrefix
