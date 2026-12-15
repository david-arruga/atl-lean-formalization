import ATL.Complexity.StackDriver
import ATL.Complexity.CanonicalDecision

/-! Sufficient local machine obligations for MC-006. The quantifiers
choose the machines and the polynomial before the input. -/
namespace ATL.Complexity.StackCriterion
open Encoding RegionPass RegionTape DecisionLink DecisionSeq CanonicalDecision

variable {n m : Nat} (M : Machine n 21) (R : Machine m 21)

def Readout (x : GameInput) (b : Nat) :=
  ∀ r : Report x.states.val, ∃ t ≤ b, ∃ i s,
    Call R (-3) (layout x [r]) t (atS r x.start) i s

abbrev machine := follow ProgramIndex.machine (follow (MarkedLoop.driver M) R)

def cost (N b : Nat) := 112*(N+5)^6 + (N*b+2*N+3) + b

variable {M R} {b : Nat}

theorem correct (x : GameInput) (body : StackDriver.Local M x b) (last : Readout R x b) :
    let w := encodeGame x
    ∃ t ≤ cost w.length b, (machine M R).FirstHalt w t (modelCheck w) := by
  obtain ⟨t,a,h⟩ := ProgramIndex.call x
  obtain ⟨u,c,g⟩ := StackDriver.compiled body
  obtain ⟨v,d,i,s,f⟩ := last (RegionEval.eval x x.formula)
  rw [RegionEval.same] at f
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).nodes
  have := Nat.mul_le_mul_right b (show x.formula.decode.nodeCount ≤ (encodeGame x).length by omega)
  refine ⟨t+(u+v),by unfold cost; omega,?_⟩
  simpa [modelCheck] using (initial (pass h (pass g f))).1

theorem budget (N c d : Nat) :
    cost N (c*(N+2)^d) ≤ (112*3^6+c+3)*(N+2)^(6+d) := by
  let k := N+2
  have first : 112*(N+5)^6 ≤ 112*3^6*k^(6+d) := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have e : (N+5)^6 ≤ (3*k)^6 := Nat.pow_le_pow_left (by unfold k; omega) _
    rw [Nat.mul_pow] at e
    exact Nat.le_trans e (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by unfold k; omega) (by omega)))
  have term : (N+1)*(c*k^d) ≤ c*k^(6+d) := by
    rw [Nat.mul_left_comm,Nat.pow_add]
    have a : N+1 ≤ k^6 := Nat.le_trans (show N+1 ≤ k^1 by simp [k])
      (Nat.pow_le_pow_right (by unfold k; omega) (by decide))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)
  have tail : k^1 ≤ k^(6+d) := Nat.pow_le_pow_right (by unfold k; omega) (by omega)
  rw [Nat.pow_one] at tail
  rw [Nat.succ_mul] at term
  unfold k at *
  rw [cost,Nat.add_mul,Nat.add_mul]
  omega

theorem sufficient (c d : Nat)
    (body : ∀ x, StackDriver.Local M x (c*((encodeGame x).length+2)^d))
    (last : ∀ x, Readout R x (c*((encodeGame x).length+2)^d)) :
    InP target := by
  apply membership_iff.mpr
  refine ⟨_,_,machine M R,112*3^6+c+3,6+d,fun x => ?_⟩
  obtain ⟨t,le,h⟩ := correct x (body x) (last x)
  exact ⟨t,Nat.le_trans le (budget ..),_,h,Iff.rfl⟩

end ATL.Complexity.StackCriterion
