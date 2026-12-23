import ATL.Encoding.ArrivalCommonOrderHalt

namespace ATL.Checks.ArrivalCommonOrder
open Encoding Encoding.Listed Encoding.Listed.Forward Common Scanner

def tapeEq (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && (List.range (w.length+2)).all fun i =>
    t.cells i == Physical.cells w i

def trialRow {k p u} (r : Row k p u) (hp : 0 < p) (suffix old : Word) : Bool :=
  let raw := (RowPass.inputField k p u hp).bits r
  let out := (RowPass.outputField k p u hp).bits (pack r)
  let t := 4*raw.length + 2*out.length + 2*extra r + 22
  let x := boot k p u 1 (raw ++ suffix) old
  let last := after (t-1) x
  let y := pulse last
  t == Order.duration r && !halted last.phase && halted y.phase &&
    tapeEq y.tapes.src suffix && tapeEq y.tapes.out (out ++ old) &&
    tapeEq y.tapes.players (Stack.unary k) && tapeEq y.tapes.width (Stack.unary (indexWidth u)) &&
    tapeEq y.tapes.buf [] && tapeEq y.tapes.trail [] &&
    RowPass.run k p u hp (raw ++ suffix) old == some (suffix,out ++ old)

def trial (n : Nat) : Bool :=
  let x := Bare.attach (Common.family n)
  let r := Forward.row x (0 : Fin 1)
  let late := Order.permute r Fin.rev
  let as := (List.finRange (n+1)).reverse.take n
  let pay := (as.map (visitCharge x (0 : Fin 1))).sum
  (ordinary r).length == (ordinary late).length &&
    (Scanner.compact r).length == (Scanner.compact late).length &&
    Order.duration late == Order.duration r + 2*pay &&
    trialRow r x.atoms.property [false,true] [true,false,true] &&
    trialRow late x.atoms.property [true,false] [false]

def noHit : Row 2 1 3 :=
  ⟨#v[false],fun _ => [[0,0],[1],[]],by intro; decide⟩

def emptyHit : Row 1 1 1 := ⟨#v[true],fun _ => [[]],by intro; decide⟩

#guard trialRow noHit (by decide) [] []
#guard trialRow emptyHit (by decide) [true] [false]
set_option maxHeartbeats 0 in
#guard (List.range 4).all trial

#print axioms ATL.Encoding.Listed.Forward.Common.Order.exact_halt
#print axioms ATL.Encoding.Listed.Forward.Common.Order.difference
#print axioms ATL.Encoding.Listed.Forward.Common.Order.best
end ATL.Checks.ArrivalCommonOrder
