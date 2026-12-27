import ATL.Complexity.BlockReduction
import ATL.Satisfiability.BlockSize

/-! A concrete bound on all output bits, including the two unary
headers and the full coalition masks. The separate transducer clock
also pays for computation and intermediate tapes. -/
namespace ATL.Complexity.BlockWriter
open Encoding ATL.Block
variable {k p : Nat}

theorem budget (f : InputFormula k 1) :
    f.payloadBits (indexWidth 1) ≤ (k+4)*f.decode.nodeCount := by
  induction f <;>
    simp only [InputFormula.payloadBits,InputFormula.decode,Formula.nodeCount,
      show indexWidth 1 = 1 by decide,Nat.mul_add,Nat.mul_one] at * <;> omega

theorem encoded (f : InputFormula k p) :
    (encodeFormula ⟨k,1,Input.out f⟩).length ≤
      k+3+(k+4)*((2*p+21)*f.decode.nodeCount+26*p+59) := by
  rw [encodeFormula_length]
  have a := budget (Input.out f)
  rw [Input.exactTree] at a
  exact Nat.add_le_add (by simp) (Nat.le_trans a (Nat.mul_le_mul_left _ (Block.size _)))

def bound (n : Nat) := n+3+(n+4)*((2*n+21)*n+26*n+59)

theorem length (w : Word) : (writer w).length ≤ bound w.length := by
  by_cases b : FlatSAT.shape w
  · obtain ⟨f,_,e⟩ := FlatSAT.parse w b
    have pos := (ATSPromise.Checked.players w).property
    rw [e,onTree f pos]
    refine Nat.le_trans (encoded f) ?_
    rw [encodeFormula_length]
    dsimp only [bound]
    have n := nodes_le_payload f (indexWidth (ATSPromise.Checked.atoms w).val)
    apply Nat.add_le_add (by omega)
    apply Nat.mul_le_mul (by omega)
    apply Nat.add_le_add _ (Nat.le_refl _)
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  · rw [reject b]
    unfold bound
    simp only [List.length_cons,List.length_nil]
    omega

end ATL.Complexity.BlockWriter
