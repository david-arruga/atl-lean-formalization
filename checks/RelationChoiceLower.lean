import ATL.Encoding.RelationChoiceLower

namespace ATL.Checks.RelationChoiceLower
open Complexity Encoding Encoding.Listed.Relation.ChoiceGraph

example : PHard (language 1 false) ∧ PHard (language 1 true) :=
  ⟨hard 1 (by decide) false,hard 1 (by decide) true⟩

example (back : Bool) : ¬ PHard (language 0 back) := by
  rw [hard_iff]
  exact Nat.lt_irrefl _

example (M : Machine 1 0) : LogSpaceMap (reductionWord M 0) :=
  SecondTable.logSpace M 0

example (L : Language) (h : InP L) :
    ∃ f, LogSpaceMap f ∧ ∀ w, (language 1 false (f w) ↔ L w) ∧
      (language 2 true (f w) ↔ L w) := by
  obtain ⟨f,map,eq⟩ := simultaneous h
  exact ⟨f,map,fun w => ⟨eq 1 (by decide) false w,eq 2 (by decide) true w⟩⟩

end ATL.Checks.RelationChoiceLower
