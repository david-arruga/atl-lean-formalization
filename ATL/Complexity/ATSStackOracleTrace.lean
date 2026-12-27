import ATL.Complexity.ATSStackOraclePlan

/-! The two clocks agree at every boundary, including after a halt.
The payload and the optional submitted word agree, and no submission
can occur at an intermediate physical tick. -/
namespace ATL.Complexity.ATSStack.Oracle
open Encoding

variable {Q K A : Type} (P : Table Q K A) (O : Word → Bool) (w : Word)

theorem cases_time (i : Nat) :
    (∀ j < i, observe P O w j = none) ∨
    ∃ j < i, (∀ k < j, observe P O w k = none) ∧ ∃ b, observe P O w j = some b := by
  induction i with
  | zero => left; simp
  | succ i ih =>
    rcases ih with a|⟨j,h,r⟩
    · cases e : observe P O w i with
      | none =>
        left
        intro j hj
        by_cases f : j = i
        · subst j; exact e
        exact a j (by omega)
      | some b => exact Or.inr ⟨i,by omega,a,b,e⟩
    · exact Or.inr ⟨j,by omega,r⟩

theorem frozen {i j : Nat} {b : Bool} (h : observe P O w i = some b) (le : i ≤ j) :
    run P O w j = run P O w i := by
  unfold observe at h
  induction le with
  | refl => rfl
  | step _ ih => rw [run,ih,tick,h]

theorem stable {n a i j : Nat} (T : ATSOracleTape.Table n a) {b : Bool}
    (h : ATSOracleTape.observe T O w i = some b) (le : i ≤ j) :
    ATSOracleTape.run T O w j = ATSOracleTape.run T O w i := by
  unfold ATSOracleTape.observe at h
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [ATSOracleTape.run,ih,ATSOracleTape.tick,ATSOracleTape.issue,h]

variable [Listing Q] [Listing K] [Listing A]

structure Snapshot (i : Nat) : Prop where
  result : ATSOracleTape.observe (compile P) O w (slot w.length i) = observe P O w i
  payload : (ATSOracleTape.run (compile P) O w (slot w.length i)).buffer = (run P O w i).buffer
  query : request P (ATSOracleTape.run (compile P) O w (slot w.length i)) =
    submitted P (run P O w i)
  silent : ∀ t, slot w.length i < t → t < slot w.length (i+1) →
    request P (ATSOracleTape.run (compile P) O w t) = none

theorem stopped {j i : Nat} (live : ∀ k < j, observe P O w k = none)
    {b : Bool} (endAt : observe P O w j = some b) (le : j ≤ i) :
    Snapshot P O w i := by
  have start := (schedule P O w j j (Nat.le_refl _) live).2.2
  have endPhys : ATSOracleTape.observe (compile P) O w (slot w.length j) = some b := by
    rw [ATSOracleTape.observe,start,observe_ready]
    exact endAt
  have stay := stable O w _ endPhys (slot_mono w.length le)
  have old := frozen P O w endAt le
  have dead (t : Nat) (ht : slot w.length i ≤ t) :
      request P (ATSOracleTape.run (compile P) O w t) = none := by
    have e := stable O w _ endPhys (Nat.le_trans (slot_mono _ le) ht)
    unfold ATSOracleTape.observe at endPhys
    rw [e,request,ATSOracleTape.issue,endPhys]
  constructor
  · rw [ATSOracleTape.observe,stay,observe,old]; exact endPhys.trans endAt.symm
  · rw [stay,start,old]; rfl
  · unfold observe at endAt
    rw [dead _ (Nat.le_refl _),old,submitted,endAt]
  · exact fun t ht _ => dead t (Nat.le_of_lt ht)

theorem snapshot (i : Nat) : Snapshot P O w i := by
  rcases cases_time P O w i with live|⟨j,lt,a,b,e⟩
  · cases h : observe P O w i with
    | some b => exact stopped P O w live h (Nat.le_refl _)
    | none =>
      obtain ⟨pc,same,start⟩ := schedule P O w i i (Nat.le_refl _) live
      let R := plan P O w i
      let j := next i (R.run w i).control
      let d := deliver P O (run P O w i)
      have cmd : R.instruction (R.run w i).control (tops (R.run w i).stacks) =
          (j,d.edits) := by
        change (j,(deliver P O (run P O w ((plan P O w i).run w i).control.val)).edits) = _
        rw [pc]
      have a := layout P O w i i
      have e : R.input = P.input := rfl
      obtain ⟨enter,query⟩ := dispatched O e a h same
      rw [← start,← ATSOracleTape.run] at enter
      have silent := (sweep e a rfl cmd enter).2
      constructor
      · rw [ATSOracleTape.observe,start,observe_ready]; rfl
      · rw [start]; rfl
      · rw [start]; exact query
      · intro t lo hi
        rw [slot_next] at hi
        rw [show t = slot w.length i+1+(t-(slot w.length i+1)) from by omega]
        exact silent _ (by omega)
  · exact stopped P O w a e (Nat.le_of_lt lt)

end ATL.Complexity.ATSStack.Oracle
