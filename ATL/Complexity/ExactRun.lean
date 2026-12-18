import ATL.Complexity.ExactPack

/-! All column passes and final packing on the indexed input. -/
namespace ATL.Complexity.ExactRun
open Encoding ExactControl ExactReturn ExactPasses ExactOutput TickPath

def cost (n : Nat) := (n+6) + n*(2*n+6) + n + (1+n*(2*n+3)+5)

theorem players (x : FormulaInput) : x.players ≤ (encodeFormula x).length := by
  rw [encodeFormula_length]; omega

theorem path (x : FormulaInput) :
    ∃ t ≤ cost (encodeFormula x).length,
      Path machine (stop machine.start (ExactInput.initial x)) t
        (ExactPack.done (encodeFormula x.tight)) := by
  have a := beginPass x
  obtain ⟨len,b⟩ := loop x.tree [] (List.finRange x.players)
  rw [List.nil_append] at len b
  rw [List.length_finRange] at b
  change (ExactInput.initial x).length = (finalRow x).length at len
  have c := finish x.tree.mentions (List.finRange x.players) (Instructions.code x.tree)
  obtain ⟨d,hd,z⟩ := ExactPack.finish (finalRow x) (ExactCommit.clean _ _ _ _)
  rw [output] at z
  have t := join (join (join a b) c) z
  let n := (encodeFormula x).length
  change Path machine _ (((ExactInput.initial x).length+6 +
    x.players*(2*(ExactInput.initial x).length+6)) + (finalRow x).length+d) _ at t
  rw [← len,ExactInput.length] at hd t
  have := Nat.mul_le_mul_right (2*n+6) (players x)
  refine ⟨_,?_,t⟩
  unfold cost
  unfold n at *
  omega

end ATL.Complexity.ExactRun
