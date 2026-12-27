import ATL.Complexity.ATSWideComplete
import ATL.Complexity.ATSWidePrice
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSWide.Tests
open Encoding Listed

private def x : Tree 2 1 := .atom 0
private def c := #v[true,false]
private def u : Tree 2 1 := .until c (.disj x x) (.neg x)
private def r : Tree 2 1 := .release c (.disj x x) (.neg x)
private def nested : Tree 2 1 := .release c (.neg u) (.until c r (.always c x))
#guard price 1 u == plain 1 u + 6
#guard price 1 r == plain 1 r + 20
#guard price 1 nested == plain 1 nested + 52
#guard (putTree (pack 0 nested) []).length == price 1 nested
#guard (readTree 2 1 (putTree (pack 0 nested) [])).isSome
#guard !(readTree 2 1 (putTree (pack 0 nested) []).dropLast).isSome
#guard ((readTree 2 1 (putTree (pack 0 nested) [false])).map Prod.snd) == some [false]

private def binary : InputFormula 2 1 := .until c (.disj (.atom 0) (.atom 0)) (.neg (.atom 0))
private def y : Source := {Raw.x with formula := binary}
private theorem good : y.Valid := Raw.valid

/-- At state one the right argument holds now but fails at
every successor. The left argument is initially false. -/
example : ATSOnWords.Holds (Wire.encode y) ∧ ¬Holds (Wire.encode y) := by
  constructor
  · refine ⟨y,Wire.roundTrip _,good,?_⟩
    rw [← Model.region_eq_satisfies]
    exact Or.inl (by change ¬decide ((1 : Fin 2) = 0) = true; decide)
  · change ¬Holds (ATSCell.wire y)
    rw [on_source y good]
    intro h
    change Raw.P.toModel.release (InputFormula.members c)
      (fun t => Raw.P.toModel.Satisfies (.atom 0) t ∨ Raw.P.toModel.Satisfies (.atom 0) t)
      (fun t => ¬Raw.P.toModel.Satisfies (.atom 0) t) 1 at h
    rw [Raw.marked] at h
    rcases (Raw.P.toModel.release_postfixed h).2 with exit|⟨m,win⟩
    · exact (by unfold Raw.U; decide : ¬(Raw.U 1 ∨ Raw.U 1)) exit
    obtain ⟨j,l⟩ := Raw.P.toModel.exists_completion _ _ m
    exact (Raw.P.toModel.release_postfixed (win j l)).1 (Raw.real _ j)

example : InDelta2P Holds := complete.1
example : InDelta2P ATSOnWords.Holds := ATSCell.listedComplete.1

end ATL.Complexity.ATSWide.Tests
