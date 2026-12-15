import ATL.Complexity.ReverseRoute

/-! First halt through preparation and the complete read-only walk.
The preparation interface is also usable with a nonempty loop body. -/
namespace ATL.Complexity.IndexedCall
open Encoding ProgramIndex ProgramMarks ReverseRoute DecisionLink DecisionSeq

theorem prepared (w : Word) :
    ∃ t ≤ 223*(w.length+5)^6, ∃ i s,
      Call prepare 0 (Machine.initialTape w) t (GameScan.valid w) i s ∧
        ∀ x, w = encodeGame x → i = w.length ∧ s = result x := by
  obtain ⟨t,le,h,post⟩ := ProgramMarks.complete w
  exact ⟨t,le,_,_,⟨_,TickPath.from_run prepare w t h.2,h.1⟩,post⟩

abbrev machine := follow prepare walk

theorem complete (w : Word) :
    ∃ t ≤ 223*(w.length+5)^6 + (2*w.length+5),
      machine.FirstHalt w t (GameScan.valid w) ∧
        ∀ x, w = encodeGame x → (machine.run w t).head = -3 ∧
          (machine.run w t).tape = result x := by
  obtain ⟨t,le,i,s,a,post⟩ := prepared w
  cases e : GameScan.valid w with
  | false =>
    rw [e] at a
    refine ⟨t,by omega,(initial (fail walk a)).1,?_⟩
    intro x h
    exact False.elim (Bool.false_ne_true (e.symm.trans ((GameScan.valid_iff ..).mpr ⟨x,h⟩)))
  | true =>
    obtain ⟨x,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨rfl,rfl⟩ := post x rfl
    rw [e] at a
    have cap := (GameBounds.decoded (x := x) (w := encodeGame x) (by simp)).nodes
    obtain ⟨h,head,tape⟩ := initial (pass a (program x).2)
    refine ⟨_,by omega,h,?_⟩
    intro y eq
    exact ⟨head,tape.trans (post y eq).2⟩

end ATL.Complexity.IndexedCall
