import ATL.Encoding.RelationChoiceSize
import ATL.Complexity.QuadraticOutput

/-! The two nonconstant headers share a quadratic form in the horizon.
The same bank can hold the vertex count minus one for the start field. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble
open ATL.Complexity ClaimGame StateCount Circular

def atoms (n a : Nat) : Quadratic :=
  ⟨4 * (cellCount n a * tripleCount n a + tripleCount n a * 3),
   4 * ((3+a)*n + cellCount n a * tripleCount n a),3⟩

def verticesAt (n a b : Nat) : Quadratic :=
  ⟨3 * (slope n a + (atoms n a).linear),3 * (base n a + (atoms n a).constant),b⟩

theorem atoms_eq (n a H : Nat) : (atoms n a).eval H = entryCount n a H + 1 := by
  unfold Quadratic.eval atoms entryCount rootCount claims challenges width
  dsimp only
  generalize cellCount n a = C
  generalize tripleCount n a = D
  grind

theorem vertices_eq (n a H : Nat) : (verticesAt n a 15).eval H = vertexCount n a H := by
  have e := atoms_eq n a H
  unfold vertexCount
  rw [StateCount.count_eq]
  unfold verticesAt Quadratic.eval factor at *
  dsimp only at *
  have b : (atoms n a).bias = 3 := rfl
  grind

theorem pred_eq (n a H : Nat) : (verticesAt n a 14).eval H = vertexCount n a H - 1 := by
  rw [← vertices_eq]
  simp only [verticesAt,Quadratic.eval]
  omega

theorem sizes (n a H : Nat) :
    1 < vertexCount n a H ∧ entryCount n a H + 1 ≤ vertexCount n a H := by
  unfold vertexCount stateCount
  omega

theorem digits (n a H : Nat) :
    RootIndex.significant ((verticesAt n a 14).eval H) = indexWidth (vertexCount n a H) := by
  rw [pred_eq,RootIndex.significant,if_neg (by have := (sizes n a H).1; omega)]
  rfl

/-- Use a larger coefficient in the initialization theorem. Its machine
takes only the bank width and clock exponent as parameters. -/
theorem room (n a : Nat) :
    ∃ b, ∀ H, 2 * vertexCount n a H ≤ Stream.ceiling b 0 H := by
  obtain ⟨b,h⟩ := (quadratic n a).2.1
  refine ⟨b,fun H => Nat.le_trans (Nat.mul_le_mul_left 2 (h H)) ?_⟩
  have e : b * (H+1)^2 ≤ claims b 0 H := by
    unfold claims width
    rw [Nat.pow_two,Nat.mul_comm b,Nat.mul_assoc,Nat.mul_comm 4,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold cellCount; omega))
  unfold Stream.ceiling stateCount
  omega

end ATL.Encoding.Listed.Relation.ChoiceGraph.Preamble
