import ATL.Encoding.ArrivalCommonPipeline
import ATL.Encoding.ArrivalCommonSharp

/-! Compact model translation on the promise of a valid pointed game.
The intermediate ordinary dictionary is charged. The output decoder and
expansion are mathematical interpretations, outside the physical clock. -/
namespace ATL.Encoding.Listed.Forward.Common.Pipeline

theorem cubic (g : Bare.Game) :
    time g ≤ 1312 * (Measure.units (Bare.attach g))^3 := by
  have a := Gate.cubic (Bare.attach g)
  have b := Writer.cubic g
  have pos : 0 < (Measure.units (Bare.attach g))^3 :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.succ_pos _) (Measure.scale (Bare.attach g)).1)
  unfold time
  omega

theorem input_cubic (g : Bare.Game) : time g ≤ 1312 * (Bare.bits g).length^3 :=
  Nat.le_trans (cubic g) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit g) _))

theorem comparison (g : Bare.Game) :
    let d := compact g
    let y := Bare.expand (restore d)
    let x := start (Bare.bits g)
    (run (time g) x).extras.hits = Physical.place (encode d) ∧
    (∀ n, halted (run n x) = true ↔ time g ≤ n) ∧
    time g ≤ 1312 * (Bare.bits g).length^3 ∧
    (encode d).length ≤ 19 * N g * (indexWidth (N g))^2 ∧
    read (encode d) = some (d,[]) ∧
    restore d = Bare.table g ∧
    d.players = g.players ∧ Sets.Reduced y ∧
    ∃ (ok : y.Valid), ∃ R,
      (Bare.attach g).game.toModel.AlternatingBisimulation (y.system ok).toModel R ∧
      (∀ s, ∃ t, R s t) ∧ (∀ t, ∃ s, R s t) ∧ R g.start d.start :=
  ⟨(physical g).1,(physical g).2,input_cubic g,upper_bits g,
    (read_iff ..).mpr (List.append_nil _).symm,exact_table g,Common.comparison g⟩

end ATL.Encoding.Listed.Forward.Common.Pipeline
