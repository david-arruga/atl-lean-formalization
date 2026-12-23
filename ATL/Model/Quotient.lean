import ATL.Model.Bisimulation

/-! Quotients of concurrent models by stable, label-homogeneous partitions.

The quotient keeps one representative's action menus in each block and projects
the successor back to blocks. Stability is stated at the move level, before a
representative is selected, so action names and action types may differ between
equivalent states. -/
namespace ATL.Model

variable {Agent State Atom Block : Type}

/-- Data and stability conditions for a partition of a model. The two move
clauses say that states in the same block match every coalition move in both
directions. -/
structure StablePartition (M : Model Agent State Atom) (block : State → Block) where
  representative : Block → State
  representative_block : ∀ b, block (representative b) = b
  atoms : ∀ {s t}, block s = block t → ∀ p, M.label s p ↔ M.label t p
  forth : M.MatchesMoves M.toGame (fun s t => block s = block t)
  back : M.MatchesMoves M.toGame (fun t s => block s = block t)

namespace StablePartition

variable {M : Model Agent State Atom} {block : State → Block}

/-- The quotient inherits the actions of the selected representative and sends
every successor to its block. -/
def quotient (P : StablePartition M block) : Model Agent Block Atom where
  Action b := M.Action (P.representative b)
  actionNonempty b := M.actionNonempty (P.representative b)
  next b j := block (M.next (P.representative b) j)
  label b := M.label (P.representative b)

/-- The projection from the original carrier to the quotient carrier is an
alternating bisimulation. -/
theorem projection (P : StablePartition M block) :
    AlternatingBisimulation M P.quotient (fun s b => block s = b) where
  atoms := by
    intro s b hs p
    subst b
    exact P.atoms (P.representative_block (block s)).symm p
  forth := by
    intro s b hs C m
    subst b
    obtain ⟨k, hk⟩ := P.forth (P.representative_block (block s)).symm C m
    refine ⟨k, ?_⟩
    intro b' hb'
    obtain ⟨j, hj, rfl⟩ := hb'
    obtain ⟨s', hs', same⟩ := hk _ ⟨j, hj, rfl⟩
    exact ⟨s', hs', same⟩
  back := by
    intro b s hs C m
    subst b
    obtain ⟨k, hk⟩ := P.back (P.representative_block (block s)).symm C m
    refine ⟨k, ?_⟩
    intro s' hs'
    obtain ⟨t', ht', same⟩ := hk _ hs'
    refine ⟨block t', ?_, same⟩
    obtain ⟨j, hj, hnext⟩ := ht'
    exact ⟨j, hj, congrArg block hnext⟩

/-- Every state agrees with its quotient block on every classical ATL formula. -/
theorem satisfies_iff (P : StablePartition M block) (f : Formula Agent Atom) (s : State) :
    M.Satisfies f s ↔ P.quotient.Satisfies f (block s) :=
  P.projection.satisfies_iff f rfl

/-- Formula truth in a quotient block does not depend on which original state
in that block is used to read it back. -/
theorem representative_independent (P : StablePartition M block) (f : Formula Agent Atom)
    {s t : State} (same : block s = block t) :
    M.Satisfies f s ↔ M.Satisfies f t := by
  rw [P.satisfies_iff f s, P.satisfies_iff f t, same]

/-- Two choices of representatives for the same stable partition give
formula-equivalent quotient states. -/
theorem quotient_independent (P Q : StablePartition M block) (f : Formula Agent Atom) (b : Block) :
    P.quotient.Satisfies f b ↔ Q.quotient.Satisfies f b := by
  have left : P.quotient.Satisfies f b ↔ M.Satisfies f (P.representative b) := by
    simpa only [P.representative_block] using (P.satisfies_iff f (P.representative b)).symm
  have right : M.Satisfies f (P.representative b) ↔ Q.quotient.Satisfies f b := by
    simpa only [P.representative_block] using Q.satisfies_iff f (P.representative b)
  exact left.trans right

end StablePartition
end ATL.Model
