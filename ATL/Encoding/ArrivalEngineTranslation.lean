import ATL.Encoding.ArrivalEngineWriter

/-! The promise is a complete, well-formed encoding. The guard is outside
the tape interval. The output tape is the original input position. -/
namespace ATL.Encoding.Listed.Forward.Engine
theorem success (w v : Word) (h : write w = some v) :
    v.length ≤ 9*w.length^3 ∧
    ∃ (x : GameInput) (t : Shared.Table) (ok : (Shared.expand t).Valid),
      w = encodeGame x ∧ Shared.decode v = some t ∧ Shared.expand t = Forward.output x ∧
      (∃ R, x.game.toModel.AlternatingBisimulation
          ((Forward.output x).system (valid x)).toModel R ∧
        (∀ s, ∃ u, R s u) ∧ (∀ u, ∃ s, R s u) ∧ R x.start (Forward.output x).start) ∧
      Wire.decideWord (Wire.encode (Shared.expand t)) = some x.check ∧
      ((Shared.expand t).system ok).toModel = (Shared.expand t).target.game.toModel ∧
      (after (2*time x) (install (boot w))).work.input = Physical.place v ∧
      (∀ n, halted (after n (install (boot w))).phase = true ↔ 2*time x ≤ n) ∧
      2*time x ≤ 282*w.length^3 + 142*w.length^2 + 150*w.length + 76 := by
  have g : Feed.write w = some v := by rw [Feed.same,← same,h]
  obtain ⟨l,x,t,ok,e,f,a,b,c,d,_⟩ := Feed.success w v g
  obtain ⟨s,r,m⟩ := physical x
  refine ⟨l,x,t,ok,e,f,a,b,c,d,?_,by rw [e]; exact r,by rw [e]; exact m⟩
  rw [e,s]
  rw [e,Feed.write,Slices.parse_eq,decodeGame_encode] at g
  have eq := Option.some.inj ((Feed.ok x).symm.trans g)
  rw [← eq]
  rfl

end ATL.Encoding.Listed.Forward.Engine
