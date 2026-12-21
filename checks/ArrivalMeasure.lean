import ATL.Encoding.ArrivalMeasureSeparation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalMeasure
open Encoding Encoding.Listed Encoding.Listed.Forward

def trial (x : GameInput) :=
  let b := Measure.units x
  let t := Engine.time x
  let y := { x with formula := .neg (.disj x.formula x.formula) }
  let f := Engine.run (t-1) (Engine.boot (encodeGame y))
  let v := Engine.step f
  2*t ≤ 802*b^3 && t == Engine.time y && (encodeGame x).length < (encodeGame y).length &&
    f.pc != .done && v.pc == .done && some v.store.aux.input == Shared.write (encodeGame y)

/-- info: true -/
#guard_msgs in
#eval (List.range 10).all fun n =>
  trial (Measure.one n) && trial (Measure.single n 0) && trial (Measure.single 0 n) &&
    trial (Diagonal.game n) && trial (Active.rotating n)

/-- info: true -/
#guard_msgs in
#eval (List.range 32).all fun n =>
  let x := Measure.one n
  let m := n+1
  let d := (x.rows x.start).menus
  m^3 ≤ Engine.time x && 2*ActionBits.size (ActionBits.store d) == m*(m+1)

end ATL.Checks.ArrivalMeasure
