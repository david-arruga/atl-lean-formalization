import ATL.Encoding.ArrivalMenuAggregate

/-! Prepared menu controls in the pointed translation. The local ticks
exclude the caller's preparation, validation and final serialization. -/
namespace ATL.Encoding.Listed.Forward.MenuControl

theorem rejection (w : Word) : (report w).1 = none ↔ decodeGame w = none := by
  rw [same,Generate.rejection]

theorem success (w v : Word) (h : (report w).1 = some v) :
    v.length ≤ 9*w.length^3 ∧ ticks w ≤ 102*w.length^3 + w.length ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = Forward.output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((Forward.output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (Forward.output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [same] at h
  obtain ⟨len,_,sem⟩ := Generate.success w v h
  exact ⟨len,(all_words w).2,sem⟩

end ATL.Encoding.Listed.Forward.MenuControl
