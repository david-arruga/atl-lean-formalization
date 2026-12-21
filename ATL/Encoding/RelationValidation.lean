import ATL.Encoding.RelationChecked
import ATL.Encoding.RelationLength

namespace ATL.Encoding.Listed.Relation.Validation
open Wire.Pull.Project

variable {k p : Block.Positive} {q : Nat}

def signature (k p : Block.Positive) := Field.positive.bits k ++ Field.positive.bits p

theorem separate (X : Board k p q) :
    Model.source (source X) = signature k p ++ bodyBits X := by
  rw [signature,List.append_assoc]
  rfl

theorem pairLayout (z : Instance) :
    pair.bits z = Model.source (source (lhs z)) ++ (z.mask.toList ++ bodyBits (rhs z)) := rfl

theorem sizes (z : Instance) :
    (Model.source (source (lhs z))).length ≤ (pair.bits z).length ∧
    (Model.source (source (rhs z))).length ≤ (pair.bits z).length := by
  rw [pairLayout,separate,separate]
  simp only [List.length_append]
  omega

def work (K B : Nat) := 384 * B^(K+3)

/-- All menu lengths are charged by the input even when a proposal
is empty. No singleton or reducedness hypothesis is used here. -/
theorem oneBound (X : Board k p q) (K B : Nat) (cap : k.val ≤ K)
    (len : (Model.source (source X)).length ≤ B) :
    2*Model.time (source X) ≤ work K B := by
  have a : (source X).players.val + 1 ≤ B ∧ (source X).atoms.val ≤ B ∧
      (source X).states.val ≤ B ∧ (source X).menuEntries ≤ B := by
    rw [Model.bits] at len
    unfold Sets.modelBits Sets.labels at len
    omega
  have e : ∀ i, entries ((source X).rows i).menus ≤ B^K := by
    intro i
    exact Nat.le_trans (row_le X i B a.2.2.2)
      (Nat.pow_le_pow_right (show 0 < B by omega) cap)
  have g := Model.subtotal (source X) B (B^K) a.1 a.2.1 a.2.2.1 len e
  unfold Model.budget at g
  unfold work
  rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ]
  omega

theorem costs (z : Instance) (K : Nat) (cap : z.left.players.val ≤ K) :
    2*Model.time (source (lhs z)) ≤ work K (pair.bits z).length ∧
    2*Model.time (source (rhs z)) ≤ work K (pair.bits z).length :=
  ⟨oneBound _ K _ cap (sizes z).1,oneBound _ K _ cap (sizes z).2⟩

end ATL.Encoding.Listed.Relation.Validation
