import ATL.Encoding.RelationChoiceLower

/-! Negative instances of the reduction are valid negative answers.
Neither rejecting malformed input nor exceeding the player cap can
account for a negative result on these words. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph
open ATL.Complexity
variable {n a k K : Nat} {L : Language} (M : Machine n a)

theorem legal_output (k : Nat) (w : Word) :
    ∃ z, decode (reductionWord M k w) = some z ∧ legal z ∧ z.left.players.val = 1 ∧
      z.left.states.val = z.states.val := by
  let B := M.circle (height k w) w
  exact ⟨Serial.instanceOf (sideGraph M B false) (sideGraph M B true),
    (decoded ..).mpr rfl,Serial.legal_pair ..,rfl,rfl⟩

theorem uncapped (k : Nat) (w : Word) (pos : 0 < K) (back : Bool) :
    (limited K (reductionWord M k w) back).1 = test (reductionWord M k w) back := by
  obtain ⟨z,e,_,one,_⟩ := legal_output M k w
  rw [limited_eq,erase_meter]
  intro y hy
  cases Option.some.inj (e.symm.trans hy)
  rwa [one]

theorem answer_iff (dec : M.DecidesWithin L (fun m => (m+2)^k))
    (w : Word) (pos : 0 < K) (back b : Bool) :
    (limited K (reductionWord M k w) back).1 = some b ↔ (b = true ↔ L w) := by
  have yes := reduction_iff M dec K pos back w
  unfold language at yes
  obtain ⟨z,e,ok,_,_⟩ := legal_output M k w
  have valid : (limited K (reductionWord M k w) back).1 ≠ none := by
    rw [uncapped M k w pos back,ne_eq,rejection]
    exact fun h => h ⟨z,(decoded ..).mp e,ok⟩
  cases b with
  | true => simpa using yes
  | false =>
    cases h : (limited K (reductionWord M k w) back).1 with
    | none => exact False.elim (valid h)
    | some v => cases v <;> simp [h] at yes ⊢ <;> exact yes

/-- Preserve both polarities even without a player cap. -/
theorem test_iff (dec : M.DecidesWithin L (fun m => (m+2)^k))
    (w : Word) (back b : Bool) :
    test (reductionWord M k w) back = some b ↔ (b = true ↔ L w) := by
  rw [← uncapped M k w (Nat.zero_lt_succ 0) back]
  exact answer_iff M dec w (Nat.zero_lt_succ 0) back b

theorem uncapped_hard (back : Bool) : PHard (fun w => test w back = some true) := by
  rintro A ⟨d,q,r,N,h⟩
  refine ⟨reductionWord N d,SecondTable.logSpace N d,fun w => ?_⟩
  simpa only [iff_true,true_iff] using test_iff N h w back true

theorem negative_hard (pos : 0 < K) (back : Bool) :
    PHard (fun w => (limited K w back).1 = some false) := by
  intro A h
  obtain ⟨d,q,r,N,dec⟩ := h.complement_closed
  refine ⟨reductionWord N d,SecondTable.logSpace N d,fun w => ?_⟩
  simpa [complement] using answer_iff N dec w pos back false

end ATL.Encoding.Listed.Relation.ChoiceGraph
