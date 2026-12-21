import ATL.Encoding.ArrivalGateModel

/-! First halt for the ordinary model input. The output has its first
bit under the head and successive bits to its left. -/
namespace ATL.Encoding.Listed.Forward.Gate
theorem modelHalt (x : GameInput) :
    let a := source (Bare.source x)
    let t := time x
    answer (run reader t a) = some true ∧
    (∀ n, n < t → answer (run reader n a) = none) ∧
    (run reader t a).back.work.input = Physical.place (Bare.result x) := by
  intro a t
  obtain ⟨g,f,_⟩ := Bare.model x
  have pos : 0 < 2*Engine.time x := by unfold Engine.time; omega
  have live : Engine.halted (Engine.after (2*Engine.time x-1) (loaded (Bare.source x))).phase =
      false := Bool.eq_false_iff.mpr (fun e => by have := (f _).mp e; omega)
  have last : Engine.halted (Engine.after (2*Engine.time x) (loaded (Bare.source x))).phase =
      true := (f _).mpr (Nat.le_refl _)
  let i := 3*(Bare.source x).length+2+(2*Engine.time x-1)
  have e : t = i+1 := by unfold t time i; omega
  have l : answer (run reader i a) = none := by
    unfold i a
    rw [loadedModel]
    simp only [active,answer,live,Bool.false_eq_true,if_false]
  refine ⟨?_,?_,?_⟩
  · unfold t a time
    rw [loadedModel]
    simp only [active,answer,last,if_true]
  · intro j lt
    cases h : answer (run reader j a) with
    | none => rfl
    | some b =>
      obtain ⟨u,eu⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
      rw [eu,add,fixed reader h] at l
      rw [l] at h
      contradiction
  · unfold t a time
    rw [loadedModel]
    exact g

end ATL.Encoding.Listed.Forward.Gate
