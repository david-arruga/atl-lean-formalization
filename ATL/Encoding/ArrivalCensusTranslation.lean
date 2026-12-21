import ATL.Encoding.ArrivalCensusWriter

/-! The census and directory calls admit a combined cubic budget.
Initialization, validation and output joining are still external. -/
namespace ATL.Encoding.Listed.Forward.Census
theorem bound (x : GameInput) :
    let N := (encodeGame x).length
    2*time x + 2*Feed.time x ≤ 264*N^3 + 122*N^2 + 98*N + 8 := by
  have a := aggregate x
  have b := Feed.aggregate x
  unfold budget at a
  unfold Feed.budget at b
  dsimp only
  omega

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [same,← Feed.same,Feed.rejection]

theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel ∧
      (target x).data.bits.length = (Slices.capacity (Slices.view x)).val ∧
      2*time x + 2*Feed.time x ≤ 264*w.length^3 + 122*w.length^2 + 98*w.length + 8 := by
  rw [same,← Feed.same] at h
  obtain ⟨l,x,t,ok,e,g,a,b,c,d,_⟩ := Feed.success w v h
  exact ⟨l,x,t,ok,e,g,a,b,c,d,Stack.unary_length _,by rw [e]; exact bound x⟩

end ATL.Encoding.Listed.Forward.Census
