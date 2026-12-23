import ATL.Encoding.RelationStackComplete

/-! A named one-tape decider. Both directions use the same time
bound at a given cap, even though their control tables differ. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable (K : Nat) (back : Bool)

def comparisonCode : FiniteCode (controlType (comparison K back)) :=
  sumCode (validationCode K) (validatedSuffix K back).states

def comparisonMachine :=
  machine (comparison K back) (comparisonCode K back).2 pairCode

def sweepLimit := comparisonBudget K false

theorem same_limit : comparisonBudget K back = sweepLimit K := by
  cases back <;> rfl

theorem sweep_poly : Pipeline.Polynomial (sweepLimit K) :=
  .add (validation_poly K) (validatedSuffix K false).poly

def deadline (n : Nat) := DoubleSweep.cost n (sweepLimit K n)

theorem deadline_poly : Pipeline.Polynomial (deadline K) :=
  .mul (sweep_poly K) (.add (.add (.mul (.const 2) .input) (sweep_poly K)) (.const 1))

theorem tape_first (w : Word) :
    ∃ d ≤ sweepLimit K w.length, ∃ b,
      (comparisonMachine K back).FirstHalt w (DoubleSweep.cost w.length d) b ∧
        (b = true ↔ ChoiceGraph.language K back w) := by
  obtain ⟨d,h,b,g,e⟩ := comparison_first K back w
  rw [same_limit] at h
  exact ⟨d,h,b,halt _ _ pairCode (raw_aligned K (validatedSuffix K back).device) g,e⟩

theorem tape_decides :
    (comparisonMachine K back).DecidesWithin (ChoiceGraph.language K back) (deadline K) := by
  intro w
  obtain ⟨d,h,b,g,e⟩ := tape_first K back w
  exact ⟨_,Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add_left h _) _),b,g,e⟩

theorem tape_observe (w : Word) :
    (comparisonMachine K back).observe w (deadline K w.length) =
      some ((limited K w back).1.getD false) := by
  obtain ⟨t,h,b,g,e⟩ := tape_decides K back w
  rw [Machine.persists _ g.1 h]
  unfold ChoiceGraph.language at e
  cases b <;> cases a : (limited K w back).1 with
  | none => simp_all
  | some bit => cases bit <;> simp_all

theorem tape_accepts (w : Word) :
    (comparisonMachine K back).observe w (deadline K w.length) = some true ↔
      ∃ z, w = pair.bits z ∧ z.left.players.val ≤ K ∧ ∃ ok : legal z, Related z back ok := by
  rw [tape_observe]
  have e := limited_iff K w back true
  simp only [true_iff] at e
  rw [← e]
  cases (limited K w back).1 <;> simp

theorem tape_polynomial :
    ∃ k, ∀ b : Bool, (comparisonMachine K b).DecidesWithin
      (ChoiceGraph.language K b) (fun n => (n+2)^k) := by
  obtain ⟨k,h⟩ := Pipeline.dominates (deadline_poly K)
  refine ⟨k,fun b w => ?_⟩
  obtain ⟨t,le,g⟩ := tape_decides K b w
  exact ⟨t,Nat.le_trans le (h _),g⟩

end ATL.Encoding.Listed.Relation.StackSweep
