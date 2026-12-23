import ATL.Encoding.RelationStackTape
import ATL.Encoding.RelationPipelineLower

/-! The cap dependence is visible on the named one-tape implementation.
This is a running-time lower bound for these machines only. -/
namespace ATL.Encoding.Listed.Relation.StackSweep
open ATL.Complexity VM Forward RelationCheck Validation

variable (K : Nat) (back : Bool)

theorem legal_first (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    let w := pair.bits z
    ∃ i ≤ validationBudget K w.length,
      (comparisonMachine K back).FirstHalt w
        (DoubleSweep.cost w.length (i+validatedSteps z back)) (VM.decision z back) := by
  let T := validatedSuffix K back
  let A := validationStage K T.device.start
  obtain ⟨i,le,g⟩ := raw_path K T.device.start (pair.bits z)
  rw [(permitted_iff ..).mpr ⟨rfl,cap,ok⟩] at g
  have h := transfer A T.device g (validated_first z K back)
  rw [← raw_initial K T.device] at h
  exact ⟨i,le,halt _ _ pairCode (raw_aligned K T.device) h⟩

theorem illegal_first (w : Word) (bad : permitted K w = none) :
    ∃ i ≤ validationBudget K w.length,
      (comparisonMachine K back).FirstHalt w (DoubleSweep.cost w.length i) false := by
  let T := validatedSuffix K back
  obtain ⟨i,le,g⟩ := raw_path K T.device.start w
  rw [bad] at g
  have h := rejected T.device g
  rw [← raw_initial K T.device] at h
  exact ⟨i,le,halt _ _ pairCode (raw_aligned K T.device) h⟩

theorem menu_lower (z : Instance) :
    (Relation.source (lhs z)).target.game.transitionCount ≤ validatedSteps z back := by
  have g := Pipeline.volume_ge (Initial.left z)
  unfold Initial.left Relation.table at g
  erw [volume_eq] at g
  change _ ≤ (Pipeline.x z).length at g
  apply Nat.le_trans g
  unfold validatedSteps indexSteps countSteps menusSteps turnSteps
  omega

theorem tape_lower (z : Instance) (cap : z.left.players.val ≤ K) (ok : legal z) :
    ∃ t, (Relation.source (lhs z)).target.game.transitionCount ^ 2 ≤ t ∧
      (comparisonMachine K back).FirstHalt (pair.bits z) t (VM.decision z back) := by
  obtain ⟨i,_,h⟩ := legal_first K back z cap ok
  have g := menu_lower back z
  refine ⟨_,?_,h⟩
  rw [Nat.pow_two,DoubleSweep.cost]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem tape_separation (C d N : Nat) :
    ∃ n, ∀ (m : Vector Bool (n+1)) (b : Bool),
      let z := stress n m
      let w := pair.bits z
      N < w.length ∧ legal z ∧ Sets.Reduced (Relation.source (lhs z)) ∧
        Sets.Reduced (Relation.source (rhs z)) ∧
        ∃ t, C*w.length^d < t ∧ (comparisonMachine (n+1) b).FirstHalt w t true := by
  obtain ⟨n,h,g⟩ := scale_witness C d N
  refine ⟨n,?_⟩
  intro m b z w
  have len : w.length = 46*n+37 := growth_size n m
  have ok : legal z := ⟨Wire.Growth.valid n,Wire.Growth.valid n⟩
  obtain ⟨t,a,f⟩ := tape_lower (n+1) b z (Nat.le_refl _) ok
  change (Wire.Growth.source n).target.game.transitionCount ^ 2 ≤ t at a
  rw [Wire.Growth.transitions,← Nat.pow_mul] at a
  have e : VM.decision z b = true :=
    (VM.semantic z b ok).mpr ((Relation.yes z b ok).mp (growth_yes n m b))
  rw [e] at f
  refine ⟨by omega,ok,clean_growth n,clean_growth n,t,?_,f⟩
  rw [len]
  exact Nat.lt_of_lt_of_le g (Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) a)

theorem no_uniform_clock :
    ¬ ∃ C d N, ∀ k : Nat, ∀ w : Word, N < w.length →
      ∃ t ≤ C*w.length^d, ∃ b, (comparisonMachine k back).FirstHalt w t b := by
  rintro ⟨C,d,N,h⟩
  obtain ⟨n,g⟩ := tape_separation C d N
  obtain ⟨len,_,_,_,t,lt,a⟩ := g (Vector.replicate (n+1) false) back
  obtain ⟨u,le,b,f⟩ := h (n+1) _ len
  have eq := (Machine.firstHalt_unique _ a f).1
  exact Nat.not_lt_of_ge (eq.symm ▸ le) lt

end ATL.Encoding.Listed.Relation.StackSweep
