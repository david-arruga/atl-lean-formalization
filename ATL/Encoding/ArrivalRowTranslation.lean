import ATL.Encoding.ArrivalRowTicks

/-! The shared word has the same semantic guarantees. Simultaneous
tape time covers the calls, with fresh label and menu inputs per row. -/
namespace ATL.Encoding.Listed.Forward.RowMachine

theorem agrees (w : Word) : write w = Ticket.writeWord w := by
  rw [same,Ticket.same,Stack.same,MenuControl.same,Generate.write,Generate.erase,(Tape.output w).1]

theorem rejection (w : Word) : write w = none ↔ decodeGame w = none := by
  rw [agrees,Ticket.rejection]

theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧ 2*ticks w ≤ 264*w.length^3 + 78*w.length^2 + 34*w.length ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation ((output x).system (Forward.valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel := by
  rw [agrees] at h
  obtain ⟨l,_,g⟩ := Ticket.success w v h
  have f := (bounds w).2
  unfold budget at f
  exact ⟨l,by omega,g⟩

end ATL.Encoding.Listed.Forward.RowMachine
