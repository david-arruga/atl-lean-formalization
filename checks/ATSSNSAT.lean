import ATL.Complexity.ATSSNSATWitness
import ATL.Complexity.ATSSNSATProposals

/-! Four levels. The first is a contradictory pair over one local
variable. Each later level negates the immediately preceding answer.
Every literal in each test clause refers to the same variable. -/
namespace ATL.Complexity.ATSSNSAT.Tests

private def flip : Instance 1 2 4 where
  clause r j _ :=
    if r.val = 0 then (.inl 0,j.val == 0)
    else (.inr ⟨r.val-1,by omega⟩,false)
  earlier := by
    intro r j i t e
    split at e
    · contradiction
    · cases e
      simp only
      omega
  positive := by decide

private def replies : Var 1 4 → Bool := Sum.elim (fun _ => false) (answer flip)

#guard (List.finRange 4).map (answer flip) == [false,true,false,true]
#guard rounds flip 1 1
#guard !rounds flip 0 1
#guard (psi 1 4 4).nodeCount == 56
#guard (states 2 4).length == 76
#guard (players 1 4).length == 6
#guard (actions (m:=1) (p:=4) 2 none).length == 6
#guard (list flip (.root 3) none (.inl 1)).length == 8
#guard (list flip (.root 3) none (.inr 1)).length == 2
#guard (list flip (.root 3) none (.inr 3)).length == 8
#guard (list flip (.negative 1) none (.inl 0)) == [.middle 1]
#guard (list flip (.middle 1) (some (.inl 0)) false) == [.root 1]
#guard resolve flip (.root 3) (play replies (.inr 0)) == .negative 0
#guard resolve flip (.root 3) (play replies (.inr 1)) == .root 1
#guard resolve flip (.root 3) (play replies (.inr 2)) == .negative 2
#guard resolve flip (.root 3) (play replies (.inr 3)) == .pattern 3 0 (fun _ => false)
#guard label flip (.pattern 3 1 (fun _ => false)) 1
#guard !label flip (.pattern 3 1 (fun _ => true)) 1
#guard label flip (.middle 3) 0
#guard !label flip (.negative 3) 0

example : (system flip).toModel.Satisfies (psi 1 4 4) (.root 3) :=
  (all_levels flip 3).mpr (by decide)

example : Witness flip 1 1 := bounded_witness flip 1 1 (by decide) (by decide)

/-- Insufficient depth can miss a true answer. At depth one, the
negative challenge would have to refute the depth-zero tautology. -/
example : ¬ Win flip 1 (.root 1) := by
  intro h
  obtain ⟨v,a,b⟩ := (root_iff flip 1 0).mp h
  obtain ⟨i,e⟩ := a 0
  change v (.inr 0) = false at e
  have check := b 0 (by decide)
  rw [e] at check
  exact (negative_iff flip 0 0).mp check ((system flip).toModel.satisfies_truth 0 _)

end ATL.Complexity.ATSSNSAT.Tests
