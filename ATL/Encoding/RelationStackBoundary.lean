import ATL.Encoding.RelationStackReduction

/-! Compare the same input on either side of the cap. A syntax or
cap error stops at the reader and incurs no model translation cost. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable (K : Nat) (back : Bool)

theorem reader_first (w : Word) (bad : Reader.read K w = none) :
    ∃ d ≤ K+26*w.length+4,
      (comparisonMachine K back).FirstHalt w (DoubleSweep.cost w.length d) false := by
  let T := validatedSuffix K back
  let C := checkModels T.device.start
  let B := splice (splitStage C.start) C
  obtain ⟨d,h,g⟩ := reader_run K B.start w
  rw [bad] at g
  have r := rejected T.device (splice_reject B g)
  rw [← raw_initial K T.device] at r
  exact ⟨d,h,halt _ _ pairCode (raw_aligned K T.device) r⟩

theorem over_cap (z : Instance) (lt : K < z.left.players.val) :
    let w := pair.bits z
    ∃ d ≤ K+26*w.length+4,
      (comparisonMachine K back).FirstHalt w (DoubleSweep.cost w.length d) false := by
  apply reader_first
  apply (Reader.read_none ..).mpr
  intro y eq
  have h := (decoded _ y).mpr eq
  rw [(decoded _ z).mpr rfl] at h
  exact (Option.some.inj h) ▸ lt

theorem cap_boundary (n : Nat) (m : Vector Bool (n+1)) :
    let z := stress n m
    let w := pair.bits z
    w.length = 46*n+37 ∧
    (∃ d ≤ n+26*w.length+4,
      (comparisonMachine n back).FirstHalt w (DoubleSweep.cost w.length d) false) ∧
    (∃ t, (2^(n+1))^2 ≤ t ∧ (comparisonMachine (n+1) back).FirstHalt w t true) := by
  intro z w
  have ok : legal z := ⟨Wire.Growth.valid n,Wire.Growth.valid n⟩
  obtain ⟨t,a,h⟩ := tape_lower (n+1) back z (Nat.le_refl _) ok
  have e : VM.decision z back = true :=
    (VM.semantic z back ok).mpr ((Relation.yes z back ok).mp (growth_yes n m back))
  rw [e] at h
  change (Wire.Growth.source n).target.game.transitionCount ^ 2 ≤ t at a
  rw [Wire.Growth.transitions] at a
  exact ⟨growth_size n m,over_cap n back z (Nat.lt_succ_self _),t,a,h⟩

end ATL.Encoding.Listed.Relation.StackSweep
