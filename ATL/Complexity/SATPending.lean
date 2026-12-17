import ATL.Complexity.SATIntervals

/-! A pending operand is consumed at every token. The first zero
delimits exactly one prefix tree, regardless of the following bits. -/
namespace ATL.Complexity.SATPending
open Encoding Instructions OpPositions TreeScan SATIndex
variable {k p : Nat}

def pending : Nat → List (Op k p) → Nat
  | j, [] => j
  | j, o :: os => pending (j-1+arity o) os

theorem peelOp {j : Nat} {o : Op k p} {os : List (Op k p)}
    (h : Forest k p (j+1) (bits (o :: os))) :
    Forest k p (j+arity o) (bits os) := by
  obtain ⟨d,r,e,tail⟩ := peel h
  change token k p (put o (bits os)) = some (d,r) at e
  rw [token_put] at e
  cases e
  exact tail

theorem count (os : List (Op k p)) (j : Nat) (h : Forest k p j (bits os))
    (n : Nat) (le : n ≤ os.length) :
    (pending j (os.take n) = 0 ↔ n = os.length) ∧ pending j (os.take n) ≤ j+n := by
  induction os generalizing j n with
  | nil =>
    cases j with
    | zero => simp at le; simp [pending,le]
    | succ j =>
      obtain ⟨_,_,e,_⟩ := peel h
      contradiction
  | cons o os ih =>
    cases j with
    | zero =>
      have e : bits (o :: os) = [] :=
        (show ∀ {w}, Forest k p 0 w → w = [] from by intro w a; cases a; rfl) h
      have u := (progress (token_put o (bits os))).1
      change put o (bits os) = [] at e
      rw [e,List.length_nil] at u
      omega
    | succ j =>
      cases n with
      | zero => simp [pending]
      | succ n =>
        have a := ih _ (peelOp h) n (by simpa using le)
        have b := (progress (token_put o (bits os))).2
        simp only [List.take_succ_cons,pending,Nat.add_sub_cancel,List.length_cons]
        omega

theorem first_zero (f : InputFormula k p) (n : Nat) (le : n ≤ f.decode.nodeCount) :
    (pending 1 ((code f).take n) = 0 ↔ n = f.decode.nodeCount) ∧
    pending 1 ((code f).take n) ≤ 1+n := by
  rw [← code_length] at le ⊢
  apply count _ _ _ _ le
  rw [show bits (code f) = putTree f [] from same_bits ..]
  exact .cons f .nil

end ATL.Complexity.SATPending
