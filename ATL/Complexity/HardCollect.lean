import ATL.Complexity.HardStream

/-! Two executable consumers of the verified stream. Collecting the output
uses a reversed list, while the length consumer retains just a counter. -/
namespace ATL.Complexity.HardCollect
open Encoding HardStream
variable {n a : Nat} (M : Machine n a) (w : Word) (k : Nat)

def collect := (write (fun xs b => b :: xs) M w k []).reverse
def count := write (fun i _ => i+1) M w k (0 : Nat)

theorem reversed (xs ys : Word) :
    xs.foldl (fun acc b => b :: acc) ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons b xs ih => simp [ih]

theorem counted (xs : Word) (j : Nat) :
    xs.foldl (fun i _ => i+1) j = j+xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons b xs ih => rw [List.foldl_cons,ih,List.length_cons]; omega

theorem word : collect M w k = HardWriter.target M k w := by
  rw [collect,exactStream,reversed,List.append_nil,List.reverse_reverse]

theorem length : count M w k = (collect M w k).length := by
  rw [count,exactStream,counted,Nat.zero_add,word]

theorem bound : count M w k ≤ HardPolynomial.coefficient n a * (w.length+2)^(max k 1 * 3) := by
  rw [length,word]
  exact HardPolynomial.length M k w

theorem correct {L : Language}
    (h : M.DecidesWithin L (fun m => 2^((m+2)^k))) :
    SATInput.language (collect M w k) ↔ L w := by
  rw [word,HardWriter.target,HardWord.correct]
  exact HardReduction.transfer M h w _ (Nat.le_refl _)

end ATL.Complexity.HardCollect
