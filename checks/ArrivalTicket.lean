import ATL.Encoding.ArrivalTicketTranslation
import ATL.Encoding.ArrivalActiveCube

namespace ATL.Checks.ArrivalTicket
open Encoding Encoding.Listed Encoding.Listed.Forward Ticket

def binary (w b : Nat) := (List.range w).reverse.map (Nat.testBit b)

def edge (u : Nat) :=
  let w := indexWidth u
  let n := min 5 u
  let b := u-n
  let ps := (List.range n).map fun i => List.replicate i (i%2 == 0)
  let bits := (List.range n).flatMap fun i =>
    putHeader i (List.replicate i (i%2 == 0) ++ binary w (b+i))
  let c := binary w b
  let a := boot (Layer.stream ps) c
  let t := time u b ps
  let z := Local.run prog (t-1) a
  let d := binary (if u == 2^w then w+1 else w) u
  !prog.final z.pc && Local.step prog z == done bits d && t ≤ 5*bits.length+2

/-- info: true -/
#guard_msgs in
#eval (List.range 130).all edge && (List.range 14).all fun i =>
  [2^i-1,2^i,2^i+1].all edge

def trial (x : GameInput) :=
  let w := encodeGame x
  let z := writeWord w
  z.isSome && z == Stack.write w && (writeWord w.dropLast).isNone &&
    (writeWord (w ++ [true])).isNone && ticks w.dropLast == 0 &&
    ticks w ≥ MenuControl.ticks w && ticks w ≤ 132*w.length^3 + 35*w.length^2 + 6*w.length

/-- info: true -/
#guard_msgs in
#eval (List.range 8).all fun n => trial (Active.rotating n) && trial (Diagonal.game n)

/-- info: true -/
#guard_msgs in
#eval (Local.run prog 4 (boot [true,false] [true])).pc == .fault

end ATL.Checks.ArrivalTicket
