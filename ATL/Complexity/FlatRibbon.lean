import ATL.Complexity.FlatPath

/-! Concatenate fixed-length truth records. The row at time zero will be the common existential root. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

variable {k p n N : Nat} {S : Type}

def row (N : Nat) (z : Word) (i : Nat) := (z.drop (i*N)).take N

def ribbon (C : Nat → Word) (l : Nat) := (List.ofFn (fun i : Fin l => C i.val)).flatten

theorem ribbon_cons (C : Nat → Word) (l : Nat) :
    ribbon C (l+1) = C 0 ++ ribbon (fun i => C (i+1)) l := by
  simp [ribbon,List.ofFn_succ]

theorem ribbon_length {C : Nat → Word} (h : ∀ i, (C i).length = N) (l : Nat) :
    (ribbon C l).length = l*N := by
  induction l generalizing C with
  | zero => simp [ribbon]
  | succ l ih =>
    rw [ribbon_cons,List.length_append,h,ih (fun _ => h _),Nat.succ_mul,Nat.add_comm]

theorem ribbon_row {C : Nat → Word} (h : ∀ i, (C i).length = N) {i l : Nat} (a : i < l) :
    row N (ribbon C l) i = C i := by
  induction l generalizing i C with
  | zero => omega
  | succ l ih =>
    rw [ribbon_cons]
    cases i with
    | zero =>
      simp only [row,Nat.zero_mul,List.drop_zero]
      exact (h 0) ▸ List.take_left
    | succ i =>
      unfold row
      rw [Nat.succ_mul,Nat.add_comm,← List.drop_drop]
      have e (w : Word) : (C 0 ++ w).drop N = w := by rw [← h 0,List.drop_left]
      rw [e]
      exact ih (fun i => h (i+1)) (Nat.lt_of_succ_lt_succ a)

end ATL.Complexity.FlatSAT.Temporal
