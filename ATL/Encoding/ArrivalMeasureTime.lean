import ATL.Encoding.ArrivalMeasureTransfer

/-! Cubic physical time in a model measure, uniform over the query and
the signature. Input and output use the same stack for the query. -/
namespace ATL.Encoding.Listed.Forward.Measure
theorem ticks (x : GameInput) :
    let B := units x
    Engine.time x ≤ 221*B^3 + 74*B^2 + 60*B + 46 := by
  have a := setup x
  have b := feed x
  have c := transfer x
  unfold Engine.time Engine.through
  dsimp only at *
  omega

theorem cubic (x : GameInput) : 2*Engine.time x ≤ 802*(units x)^3 := by
  have a := ticks x
  obtain ⟨_,_,_,_,b,c⟩ := scale x
  have h : 0 < units x := by unfold units; have := x.states.property; omega
  omega

theorem fixed (x : GameInput) (k p : Nat) (hk : x.players.val ≤ k) (hp : x.atoms.val ≤ p) :
    2*Engine.time x ≤ 802*(k+p+1)^3*(x.states.val+x.game.transitionCount)^3 := by
  let M := x.states.val+x.game.transitionCount
  have g : 0 < M := by unfold M; have := x.states.property; omega
  have a := Nat.le_mul_of_pos_right (k+p) g
  have h : units x ≤ (k+p+1)*M := by rw [Nat.succ_mul]; unfold M units at *; omega
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (cubic x) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3))

theorem physical (x : GameInput) :
    let a := Engine.install (Engine.boot (encodeGame x))
    let t := 2*Engine.time x
    (Engine.after t a).work.input = Physical.place (Shared.encode (Shared.pack x)) ∧
    (∀ n, Engine.halted (Engine.after n a).phase = true ↔ t ≤ n) ∧
    t ≤ 802*(units x)^3 := by
  obtain ⟨g,f,_⟩ := Engine.physical x
  refine ⟨?_,f,cubic x⟩
  rw [g,← packed,Engine.output]
  rfl

end ATL.Encoding.Listed.Forward.Measure
