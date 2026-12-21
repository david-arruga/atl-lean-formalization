import ATL.Encoding.ArrivalPrimeWriter
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalPrime
open Encoding Encoding.Listed Encoding.Listed.Forward

def binary (w b : Nat) := (List.range w).reverse.map (Nat.testBit b)

def test (u : Nat) :=
  let q := u/2
  let f : Stack.Bank Word := Stack.uniform [false,true]
  let w := indexWidth u
  let a := Gauge.loadWidth f u
  let t := Gauge.widthTime u
  let y := Local.run (Gauge.prog .target) (t-1) a
  let z := Local.step (Gauge.prog .target) y
  let b := Gauge.seed f u q
  let k := Gauge.addressTime u q
  let v := Local.run (Gauge.prog .address) k b
  y.pc != .done && z.pc == .done && z.data.width == Stack.unary w &&
    z.data.dst == List.replicate w false && z.data.menu == Stack.unary u &&
    v.data.action == binary w q && v.data.menu == Stack.unary q &&
    v.data.right == f.right && v.pc == .done

/-- info: true -/
#guard_msgs in
#eval (List.range 128).all (fun n => test (n+1)) &&
  (List.range 9).all fun j => [2^(j+1)-1,2^(j+1),2^(j+1)+1].all test

def trial (x : GameInput) :=
  let w := encodeGame x
  let t := Prime.time x
  let a := Prime.start x
  let b := Local.run Prime.prog (t-1) a
  let c := Local.step Prime.prog b
  let d := x.states.val + x.game.transitionCount
  b.pc != .done && c == Prime.ready x && c.data.action == binary (indexWidth d) x.states.val &&
    c.data.bits == Stack.unary d && Prime.enter c.data == Feed.start x &&
    t ≤ Prime.budget w.length && Prime.write w == Shared.write w &&
    (Prime.write w.dropLast).isNone && (Prime.write (w ++ [false])).isNone

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

end ATL.Checks.ArrivalPrime
