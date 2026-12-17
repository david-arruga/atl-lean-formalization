import ATL.Complexity.SATReadRows

/-! A binary-input machine for the ordered closure descriptor table.
The halt bit reports well-formedness. The clock stops after writing
the table, before expanding any descriptor or enumerating types. -/
namespace ATL.Complexity.SATCompileRows
open Encoding SATLayout SATStamp SATReadRows DecisionLink DecisionSeq

def machine := convert (follow (TrackProduct.lift inputView SATDistinct.machine) SATMarkSweep.machine)
def budget (n : Nat) := SATDistinct.budget n + SATMarkSweep.budget n

theorem visit_bound (n : Nat) : SATPrior.cost n ≤ 500*(n+5)^5 := by
  have sq : n^2 ≤ (n+5)^5 := Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ n+5) 2)
    (Nat.pow_le_pow_right (by omega) (by decide))
  have low : 5*(n+5) ≤ (n+5)^5 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold SATPrior.cost SATVisit.price SATGroupTest.price SATEntryTest.bound
  omega

theorem row_bound (n : Nat) : SATMarkSweep.price n ≤ 2020*(n+5)^6 := by
  have h : (n+1)*SATPrior.cost n ≤ 500*(n+5)^6 := by
    rw [Nat.pow_succ (n+5) 5,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul (visit_bound n) (by omega)
  have low : 5*(n+5) ≤ (n+5)^6 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold SATMarkSweep.price SATKeep.budget SATKeep.price SATPrior.budget
  omega

theorem bound (n : Nat) : budget n ≤ 2112*(n+5)^7 := by
  have h : (n+1)*SATMarkSweep.price n ≤ 2020*(n+5)^7 := by
    rw [Nat.pow_succ (n+5) 6,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul (row_bound n) (by omega)
  have low : (n+5)^1 ≤ (n+5)^7 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [Nat.pow_one] at low
  have := SATClassify.bound n
  unfold budget SATMarkSweep.budget
  omega

theorem run (w : Word) :
    ∃ t ≤ budget w.length, ∃ l v,
      Call machine 0 (Machine.initialTape w) t (SATInput.parse w).isSome l v ∧
      ∀ x, SATInput.parse w = some x → l = -3 ∧ v = output x := by
  obtain ⟨_,le,l,v,path,post⟩ := SATDistinct.run w
  have a := TrackProduct.call inputView clear path
  cases h : SATInput.parse w with
  | none =>
    rw [h] at a
    have p := SATLayout.call (fail SATMarkSweep.machine a)
    have eq := SATLayout.initialTape
    unfold start at eq
    rw [eq] at p
    exact ⟨_,Nat.le_trans le (Nat.le_add_right ..),_,_,p,by simp⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x h
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp h
    rw [h,classified] at a
    obtain ⟨_,hu,rest⟩ := SATMarkSweep.call x pos
    have p := SATLayout.call (pass a rest)
    have eq := SATLayout.initialTape
    unfold start at eq
    rw [eq] at p
    exact ⟨_,Nat.add_le_add le hu,_,_,p,by simp [output]⟩

theorem complete (w : Word) :
    ∃ t ≤ 2112*(w.length+5)^7, machine.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        let c := machine.run w t
        c.head = -3 ∧ c.tape = output x ∧
          recover c.tape w.length = SATRetain.representatives x ∧
          (recover c.tape w.length).map (SATVirtual.key x) =
            (TypeElimination.closure x.tree).map SATIntervals.payload := by
  obtain ⟨t,le,l,v,path,post⟩ := run w
  obtain ⟨halt,head,tape⟩ := initial path
  refine ⟨t,Nat.le_trans le (bound _),halt,?_⟩
  intro x hx
  obtain ⟨rfl,rfl⟩ := post x hx
  obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp hx
  refine ⟨head,tape,?_⟩
  rw [tape]
  exact ⟨ordered x,closure x⟩

end ATL.Complexity.SATCompileRows
