import ATL.Complexity.ATSVerifierCorrect
import ATL.Complexity.ATSClauseCNFChain

/-! Exact dimensions for the tableau and for its subsequent
conversion to three-literal clauses. The alphabet and control size
are parameters of the verifier. Time and space enter quadratically
through the number of tableau positions. -/
namespace ATL.Complexity.ATSVerifier
open Circular Encoding ATSClauses

variable {n a m : Nat} (M : Machine n a)

def clauses (n a H : Nat) :=
  2 * width H + ClaimGame.challenges n a H + width H * ClaimGame.cellCount n a

def literals (n a H : Nat) :=
  4 * width H + 4 * ClaimGame.challenges n a H + 2 * (width H * ClaimGame.cellCount n a)

private theorem block_length {α : Type} {k : Nat} (c : Numbering α k)
    (f : α → List (Literal m)) : (block c f).length = k := by
  simp [block]

private theorem block_literals {α : Type} {k : Nat} (c : Numbering α k)
    (f : α → List (Literal m)) (b : Nat) (h : ∀ i, (f i).length = b) :
    CNF.occurrences (block c f) = b*k := by
  simp only [CNF.occurrences,block,List.map_map,Function.comp_def,h]
  rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.mul_comm]

private theorem append_literals (f g : CNF.Form m) :
    CNF.occurrences (f ++ g) = CNF.occurrences f + CNF.occurrences g := by
  simp [CNF.occurrences]

theorem formula_length (H p : Nat) (w : Word) :
    (formula M H p w).length = clauses n a H := by
  simp only [formula,tableau,List.length_append,block_length,clauses]
  omega

theorem formula_literals (H p : Nat) (w : Word) :
    CNF.occurrences (formula M H p w) = literals n a H := by
  simp only [formula,tableau,append_literals,literals]
  rw [block_literals _ _ 2 (fun _ => rfl),block_literals _ _ 2 (fun _ => rfl),
    block_literals _ _ 4 (fun _ => rfl),block_literals _ _ 2 (fun _ => rfl)]
  omega

theorem dimensions (H p : Nat) (w : Word) :
    CNF.variables (formula M H p w) =
        count n a H p + clauses n a H + literals n a H + 1 ∧
    CNF.count (formula M H p w) = 2*clauses n a H + literals n a H + 1 := by
  simpa only [formula_length,formula_literals] using CNF.counts (formula M H p w)

end ATL.Complexity.ATSVerifier
