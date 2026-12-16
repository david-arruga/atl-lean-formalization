import ATL.Complexity.TreeFrontier

/-! A left spine attains the pending handle bound for every positive
constructor count, using just one declared atom. -/
namespace ATL.Complexity.TreeFrontierSharp
open Encoding TreeBuilder TreeFrontier WordPath PrefixImage
variable {k p : Nat} (a : Fin p)

def spine (f : InputFormula k p) : Nat → InputFormula k p
  | 0 => f
  | n+1 => .disj (spine f n) (.atom a)

theorem size (f : InputFormula k p) (n : Nat) :
    (spine a f n).decode.nodeCount = 2*n+f.decode.nodeCount := by
  induction n with
  | zero => simp [spine]
  | succ n ih =>
    simp only [spine,InputFormula.decode,Formula.nodeCount] at *
    omega

theorem descend (f : InputFormula k p) (n : Nat) (b : Image) (fs : List (InputFormula k p)) :
    (pending (iterate tick (5*n) (.next b (spine a f n :: fs)))).length = n+1+fs.length := by
  induction n generalizing b fs with
  | zero => simp [iterate,pending,Nat.add_comm]
  | succ n ih =>
    rw [Nat.mul_succ]
    have h := ih (PrefixStore.push b (Instructions.Op.disj (k := k) (p := p))) (.atom a :: fs)
    rw [List.length_cons,show n+1+(fs.length+1) = n.succ+1+fs.length by omega] at h
    exact h

include a in
theorem sharp (b : Image) (N : Nat) (pos : 0 < N) :
    ∃ (f : InputFormula k p) (n : Nat), f.decode.nodeCount = N ∧
      (pending (iterate tick n (TreeCompile.initial b f))).length = (N+1)/2 := by
  let f : InputFormula k p := if N%2 = 1 then .atom a else .neg (.atom a)
  let r := (N-1)/2
  refine ⟨spine a f r,5*r,?_,?_⟩
  · rw [size]
    unfold r f
    split <;> simp only [InputFormula.decode,Formula.nodeCount] <;> omega
  · rw [TreeCompile.initial,descend,List.length_nil]
    unfold r
    omega

end ATL.Complexity.TreeFrontierSharp
