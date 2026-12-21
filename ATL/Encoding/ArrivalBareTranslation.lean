import ATL.Encoding.ArrivalBareHalt

/-! Model-only interface on the promise of a valid pointed CGS. Any
suffix survives unchanged. No validator or query parser occurs in this run. -/
namespace ATL.Encoding.Listed.Forward.Bare
open Engine

theorem physical (x : GameInput) (v : Word) :
    let a := install (boot (source x ++ v))
    let t := 2*time x
    (after t a).work.input = Physical.place (result x ++ v) ∧
    (∀ n, halted (after n a).phase = true ↔ t ≤ n) ∧
    t ≤ 802*(Measure.units x)^3 := by
  dsimp only
  refine ⟨?_,?_,Measure.cubic x⟩
  · rw [even,(execution x v).1]
    rfl
  · intro n
    rw [observation,(execution x v).2]
    omega

theorem model (x : GameInput) :
    let a := install (boot (source x))
    let t := 2*time x
    (after t a).work.input = Physical.place (result x) ∧
    (∀ n, halted (after n a).phase = true ↔ t ≤ n) ∧
    t ≤ 802*(Measure.units x)^3 ∧
    Shared.expand (Shared.pack x) = Forward.output x ∧
    (∃ R, x.game.toModel.AlternatingBisimulation
      ((Forward.output x).system (valid x)).toModel R ∧
      (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (Forward.output x).start) := by
  have g := physical x []
  simp only [List.append_nil] at g
  have h : Engine.write (encodeGame x) = some (Shared.encode (Shared.pack x)) := by
    rw [Engine.same,Shared.write,decodeGame_encode]
    rfl
  obtain ⟨_,y,_,_,e,_,_,b,_⟩ := Engine.success _ _ h
  have eq := congrArg decodeGame e
  rw [decodeGame_encode,decodeGame_encode] at eq
  cases Option.some.inj eq
  exact ⟨g.1,g.2.1,g.2.2,Shared.expansion x,b⟩

end ATL.Encoding.Listed.Forward.Bare
