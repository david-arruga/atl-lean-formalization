import ATL.Encoding.ArrivalBareComparison
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalGate
open Encoding Encoding.Listed Encoding.Listed.Forward Complexity

def promised (x : GameInput) (v : Word) :=
  let w := Bare.source x ++ v
  let t := Engine.time x
  let s := Engine.run (t-1) (Engine.boot w)
  let r := Engine.step s
  s.pc != .done && r.pc == .done && r.store.aux.input == Bare.result x ++ v &&
    Bare.write w == Bare.result x ++ v

/-- info: true -/
#guard_msgs in
#eval (List.range 5).all fun n =>
  [Measure.one n,Measure.single n 0,Active.rotating n].all fun x =>
    [[],[true],[false],[true,true,false,true],putTree x.formula []].all (promised x)

def test {n a : Nat} (M : Machine n a) (w : Word) (v : Option Word) :=
  let rec loop : Nat → Gate.System n a → Bool
    | 0,_ => false
    | j+1,s =>
      match Gate.answer s with
      | none => loop j (Gate.tick M s)
      | some ok =>
        if ok then
          let r := s.back.work.input
          match v with
          | none => false
          | some bits => r.head == bits.length && r.cells 0 == none &&
            (List.range bits.length).all (fun i => r.cells (r.head-i) == bits[i]?)
        else v.isNone
  loop 500000 (Gate.start M w)

/-- info: true -/
#guard_msgs in
#eval [[],[true],[false],[true,false,true,false]].all fun w =>
  test WordValidator.machine w none

/-- info: true -/
#guard_msgs in
#eval [Measure.one 0,Measure.one 1,Measure.single 1 1].all fun x =>
  let w := encodeGame x
  test WordValidator.machine w (Shared.write w) &&
    test WordValidator.machine w.dropLast none && test WordValidator.machine (w++[false]) none

def negative : GameInput :=
  let x := Measure.one 0
  { x with formula := .neg x.formula }

/-- info: true -/
#guard_msgs in
#eval !negative.check &&
  test WordValidator.machine (encodeGame negative) (Shared.write (encodeGame negative))

def modelTrial (x : GameInput) :=
  let w := Bare.source x
  let v := Bare.result x
  let j := Gate.time x
  let y := Gate.run Gate.reader (j-1) (Gate.source w)
  let z := Gate.tick Gate.reader y
  let r := z.back.work.input
  let src := Bare.readGame (w++[true,false])
  let dst := Bare.read (v++[true,false])
  src.any (fun p => Bare.bits p.1 == w && p.2 == [true,false]) &&
    dst.any (fun p => Bare.encode p.1 == v && p.2 == [true,false]) &&
    (Bare.read v.dropLast).isNone && (Bare.readGame w.dropLast).isNone &&
    (Gate.answer y).isNone && Gate.answer z == some true && r.head == v.length &&
    (List.range v.length).all (fun i => r.cells (r.head-i) == v[i]?)

/-- info: true -/
#guard_msgs in
#eval [negative,Measure.single 2 0,Measure.one 2,Active.rotating 0].all modelTrial

end ATL.Checks.ArrivalGate
