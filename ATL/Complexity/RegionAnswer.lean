import ATL.Complexity.TruthLookup

/-! Uniform final readout. A false truth bit is a genuine negative
decision, not a failed navigation step. No restoration is needed after it. -/
namespace ATL.Complexity.RegionAnswer
open Encoding RegionPass RegionTape ReadoutPrefix StartRegister TruthLookup DecisionLink DecisionSeq

abbrev answer := BitDispatch.branch (stop 21 false) (stop 21 true)
abbrev prepare := follow ReadoutPrefix.machine
  (follow (ReadoutCut.machine .blank) (follow ReadoutCut.advance StartRegister.set))
abbrev finish := follow StackTravel.enter (follow LabelControl.machine answer)
abbrev machine := follow prepare finish

variable (x : GameInput) (r : Report x.states.val)

theorem decideBit :
    let i := top x r+x.start.val
    Call answer i (tape x r) 1 (atS r x.start) (i+1) (tape x r) := by
  have e := bit x r x.start
  cases h : atS r x.start with
  | false =>
    rw [h] at e
    exact BitDispatch.zero _ e (stopped ..)
  | true =>
    rw [h] at e
    exact BitDispatch.one _ e (stopped ..)

theorem setup :
    let n := (encodeGame x).length
    ∃ t ≤ 8*(n+2)^2+3*n+15, Call prepare (-3) (layout x [r]) t true (-3) (tape x r) := by
  obtain ⟨t,l,p⟩ := ReadoutPrefix.call x r
  have a := ReadoutCut.applyCut x (cells [r])
  have b := ReadoutCut.headers x (cells [r])
  have z := pass p (pass a (pass b (install x (cells [r]))))
  have := cap x
  have := position x
  have := room x
  exact ⟨_,by omega,z⟩

theorem lookupBound :
    let n := (encodeGame x).length
    time x r ≤ (n+1)*(6*n+11)+2*n+2 := by
  have a := originEq x r
  have b := cap x
  have c := room x
  have d := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have e := LabelLookup.exactCost (top x r) (left x) (AtomSite.codeword x.start).length
    x.start.val (by omega)
  dsimp only
  unfold time
  apply Nat.le_trans (Nat.le_add_right _ (x.start.val*(x.start.val+1)))
  rw [e,AtomSite.size]
  unfold ReadoutPrefix.limit at *
  rw [Nat.add_assoc _ (2*(encodeGame x).length) 2]
  apply Nat.add_le_add _ (by omega)
  exact Nat.mul_le_mul (by omega) (by unfold LabelCycle.time; omega)

def budget (n : Nat) := 8*(n+2)^2+(n+1)*(6*n+11)+6*n+21

theorem complete :
    ∃ t ≤ budget (encodeGame x).length, Call machine (-3) (layout x [r]) t
      (atS r x.start) (top x r+x.start.val+1) (tape x r) := by
  obtain ⟨t,l,h⟩ := setup x r
  have z := StackTravel.top (base x) [r] (safe x)
  have f := pass h (pass z (pass (TruthLookup.call x r) (decideBit x r)))
  have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).states
  have len : (cells [r]).length = x.states.val+1 := by simp [RegionTape.length]
  have := lookupBound x r
  exact ⟨_,by unfold budget; omega,f⟩

theorem quadratic (n : Nat) : budget n ≤ 20*(n+2)^2 := by
  unfold budget
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_left_comm n 6,
    Nat.mul_comm n 2,Nat.mul_comm n 11]
  omega

theorem readout : StackCriterion.Readout machine x (20*((encodeGame x).length+2)^2) := by
  intro r
  obtain ⟨t,l,h⟩ := complete x r
  exact ⟨_,Nat.le_trans l (quadratic _),_,_,h⟩

end ATL.Complexity.RegionAnswer
