import ATL.Encoding.RelationStackValidate

/-! A finite machine for each fixed player cap and comparison mode.
The zero-cap language is empty. Every positive cap gives a P-complete
language under the repository's log-space reductions. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable (K : Nat) (back : Bool)

def comparison :=
  let T := validatedSuffix K back
  chain (validationStage K T.device.start) T.device

def comparisonBudget (n : Nat) := validationBudget K n + (validatedSuffix K back).budget n

theorem comparison_first (w : Word) :
    let D := comparison K back
    ∃ t ≤ comparisonBudget K back w.length, ∃ b,
      First D D.start (initialData D w) t b ∧ (b = true ↔ ChoiceGraph.language K back w) := by
  let T := validatedSuffix K back
  obtain ⟨d,h,g⟩ := full_feed K back w
  obtain ⟨t,a,f⟩ := fed_run T (validationStage K T.device.start) g
  exact ⟨t,Nat.le_trans a (Nat.add_le_add_right h _),f⟩

theorem comparison_inP : InP (ChoiceGraph.language K back) :=
  let T := validatedSuffix K back
  inP_of_feed T (validationStage K T.device.start) (validationCode K) ⟨_,pairCode⟩
    (raw_aligned K T.device) (validationBudget K) (validation_poly K) (full_feed K back)

theorem comparison_complete (pos : 0 < K) :
    InP (ChoiceGraph.language K back) ∧ PHard (ChoiceGraph.language K back) :=
  ⟨comparison_inP K back,ChoiceGraph.hard K pos back⟩

theorem comparison_complete_iff :
    (InP (ChoiceGraph.language K back) ∧ PHard (ChoiceGraph.language K back)) ↔ 0 < K :=
  ⟨fun h => (ChoiceGraph.hard_iff K back).mp h.2,comparison_complete K back⟩

end ATL.Encoding.Listed.Relation.StackSweep
