import ATL.Complexity.StrideStep

/-! The proof follows a field ordinal and an offset within it.
The finite control follows only the on-tape clock and endpoints. -/
namespace ATL.Complexity.StrideLoop
open FieldDirectory DecisionLink FieldCell TickPath StrideTape DecisionSeq

abbrev machine := DecisionCycle.loop (stop 864 true) StrideControl.machine

variable (d : FieldDirectory.Row) (s : Tape 21)
def At (p : Int) (u : Nat) := ∃ i, i < d.count ∧ u < d.width ∧ p = (addr d i : Int)+u

theorem progress {p : Int} {u : Nat} (a : At d p u) :
    let v := if u+1 = d.width then 0 else u+1
    d.start ≤ p ∧ p < finish d ∧
    (tag d (p+1) = if p+1 = finish d then .last
      else if u+1 = d.width then .more else .plain) ∧
    (p+1 = finish d → v = 0) ∧ (p+1 ≠ finish d → At d (p+1) v) := by
  obtain ⟨i,h,l,e⟩ := a
  have g := stride d i
  have m := (range d h).2
  have y := room d i
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · by_cases eq : u+1 = d.width
    · have r : p+1 = addr d (i+1) := by omega
      rw [r,FieldDirectory.next d h,if_pos eq]
      by_cases last : i+1 = d.count
      · rw [last,if_neg (by omega),finish,if_pos rfl]
      · have : addr d (i+1) < finish d := strict d (by omega)
        rw [if_pos (by omega : i+1 < d.count),if_neg (by omega)]
    · rw [if_neg (by omega : p+1 ≠ finish d),if_neg eq]
      exact inside d h _ (by omega) (by omega)
  · intro j
    simp only [show u+1 = d.width by omega,if_true]
  · intro j
    split
    · exact ⟨i+1,by
        apply Nat.lt_of_not_ge
        intro bad
        have eq : i+1 = d.count := by omega
        rw [eq] at g
        unfold finish at j
        omega,d.wide,by omega⟩
    · exact ⟨i,h,by omega,by omega⟩

theorem run (r : Nat) (p : Int) (u : Nat) (a : At d p u) (len : p+r+1 = finish d) :
    ∃ t ≤ (r+1)*(4*finish d+6), Call machine p (state d s p u false) t true (finish d)
      (state d s (finish d) 0 false) := by
  induction r generalizing p u
  all_goals
    obtain ⟨lo,lt,h,g,l⟩ := progress d a
    have le := a.choose_spec.2.1
    have y := StrideStep.call d s p u lt le h
    have z := StrideStep.cap d p u lo le
    have init := stopped p (state d s p u false) true
  case zero =>
    have e : p+1 = finish d := by omega
    rw [decide_eq_false (by exact fun k => k e : ¬ p+1 ≠ finish d),g e,e] at y
    exact ⟨_,by omega,DecisionCycle.done init y⟩
  case succ r ih =>
    have e : p+1 ≠ finish d := by omega
    rw [decide_eq_true e] at y
    obtain ⟨t,c,f⟩ := ih _ _ (l e) (by omega)
    exact ⟨_,by rw [Nat.succ_mul]; omega,DecisionCycle.again init y f⟩

theorem full :
    ∃ t ≤ (finish d-d.start)*(4*finish d+6), Call machine d.start (state d s d.start 0 false)
      t true (finish d) (state d s (finish d) 0 false) := by
  have a : At d d.start 0 := ⟨0,d.nonempty,d.wide,by simp [addr]⟩
  have := (progress d a).2.1
  have p := run d s (finish d-d.start-1) _ _ a (by omega)
  rw [show finish d-d.start-1+1 = finish d-d.start by omega] at p
  exact p

end ATL.Complexity.StrideLoop
