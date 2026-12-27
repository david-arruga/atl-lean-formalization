import ATL.Complexity.ATSStackOracleDecision

/-! No internal transition introduces a premature result. This proof
also identifies the first halt when the oracle is used adaptively. -/
namespace ATL.Complexity.ATSStack.Oracle
open Listing Encoding
variable {Q K A I : Type} [Listing Q] [Listing K] [Listing A] [Listing I]
  (P : Table Q K A) (O : Word → Bool) (w : Word)

theorem internal_live (q : Q) (v : Word) (c : Model I K A)
    (live : internal (read c.control : PC I K A) = true) :
    (compile P).answer (lift c q v).work.control = none := by
  simp only [lift,place,compile,read_code]
  cases h : (read c.control : PC I K A) <;> simp [h,internal,relabel,answer] at *

theorem before_boundary (i : Nat) (live : ∀ j ≤ i, observe P O w j = none) :
    ATSOracleTape.observe (compile P) O w (slot w.length (i+1)-1) = none := by
  obtain ⟨pc,same,start⟩ := schedule P O w i i (Nat.le_refl _)
    (fun j hj => live _ (Nat.le_of_lt hj))
  let R := plan P O w i
  let j := next i (R.run w i).control
  let d := deliver P O (run P O w i)
  have cmd : R.instruction (R.run w i).control (tops (R.run w i).stacks) =
      (j,d.edits) := by
    change (j,(deliver P O (run P O w ((plan P O w i).run w i).control.val)).edits) = _
    rw [pc]
  have a := layout P O w i i
  have e : R.input = P.input := rfl
  have enter := (dispatched O e a (live _ (Nat.le_refl _)) same).1
  rw [← start,← ATSOracleTape.run] at enter
  let k := 2*(max w.length 1+i)+2
  have step := (sweep_prefix e a rfl cmd enter k (by unfold k; omega)
    (by unfold k; omega)).1
  rw [ATSOracleTape.observe,show slot w.length (i+1)-1 = slot w.length i+1+k by
    rw [slot_next]; unfold k; omega,step]
  exact internal_live P _ _ _ (interior a rfl k (by unfold k; omega) (by unfold k; omega))

def FirstHalt (i : Nat) (b : Bool) :=
  observe P O w i = some b ∧ ∀ j < i, observe P O w j = none

def PhysicalFirst (t : Nat) (b : Bool) :=
  ATSOracleTape.observe (compile P) O w t = some b ∧
    ∀ j < t, ATSOracleTape.observe (compile P) O w j = none

theorem first_halt {i : Nat} {b : Bool} (h : FirstHalt P O w i b) :
    PhysicalFirst P O w (slot w.length i) b := by
  refine ⟨(snapshot P O w i).result.trans h.1,?_⟩
  intro t ht
  cases i with
  | zero => simp [slot,Program.elapsed] at ht
  | succ i =>
    have a := before_boundary P O w i (fun j hj => h.2 j (by omega))
    cases e : ATSOracleTape.observe (compile P) O w t with
    | none => rfl
    | some c =>
      have f := stable O w _ e (show t ≤ slot w.length (i+1)-1 from by omega)
      rw [ATSOracleTape.observe,f] at a
      unfold ATSOracleTape.observe at e
      rw [e] at a; contradiction

theorem first_iff (t : Nat) (b : Bool) :
    PhysicalFirst P O w t b ↔ ∃ i, FirstHalt P O w i b ∧ t = slot w.length i := by
  constructor
  · intro h
    have stay := stable O w _ h.1 (show t ≤ slot w.length t from Nat.le_add_left _ _)
    have endAt : observe P O w t = some b := by
      rw [← (snapshot P O w t).result,ATSOracleTape.observe,stay]
      exact h.1
    have first : ∃ i, FirstHalt P O w i b := by
      rcases cases_time P O w t with all|⟨j,hj,prior,c,hc⟩
      · exact ⟨t,endAt,all⟩
      · unfold observe at endAt
        rw [frozen P O w hc (Nat.le_of_lt hj)] at endAt
        exact ⟨j,endAt,prior⟩
    obtain ⟨i,f⟩ := first
    have g := first_halt P O w f
    refine ⟨i,f,?_⟩
    by_cases earlier : t < slot w.length i
    · have a := g.2 t earlier
      rw [h.1] at a; contradiction
    by_cases later : slot w.length i < t
    · have a := h.2 _ later
      rw [g.1] at a; contradiction
    omega
  · rintro ⟨i,a,rfl⟩
    exact first_halt P O w a

end ATL.Complexity.ATSStack.Oracle
