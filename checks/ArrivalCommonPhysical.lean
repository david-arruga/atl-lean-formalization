import ATL.Encoding.ArrivalCommonLinear

namespace ATL.Checks.ArrivalCommonPhysical
open Encoding Encoding.Listed Encoding.Listed.Forward
open Common.Scanner

def sample (m n : List (List (Fin 3))) (hm : 0 < m.length) (hn : 0 < n.length)
    (b : Bool) : Row 2 2 3 where
  labels := #v[b,!b]
  moves i := if i.val = 0 then m else n
  positive i := by split <;> assumption

def emptyHit := sample [[]] [[0],[1]] (by decide) (by decide) true
def lateHit := sample [[0,0],[]] [[2,1]] (by decide) (by decide) false
def both := sample [[2]] [[1,2]] (by decide) (by decide) true
def miss := sample [[0],[1]] [[],[2,2],[0]] (by decide) (by decide) false

def tapeEq (t : Physical.Tape) (w : Word) : Bool :=
  t.head == (w.length : Int) && (List.range (w.length+2)).all fun i =>
    t.cells i == Physical.cells w i

def trial (rs : List (Row 2 2 3)) : Bool :=
  let s := [true,false,true]
  let o := [false,true]
  let i := (rs.flatMap (Common.RowPass.inputField 2 2 3 (by decide)).bits) ++ s
  let y := (rs.reverse.flatMap fun r =>
    (Common.RowPass.outputField 2 2 3 (by decide)).bits (Common.pack r)) ++ o
  let x := boot 2 2 3 rs.length i o
  let t := ticks rs
  let before := after (t-1) x
  let last := pulse before
  !halted before.phase && halted last.phase &&
    tapeEq last.tapes.src s && tapeEq last.tapes.out y &&
    tapeEq last.tapes.width (Stack.unary (indexWidth 3)) &&
    tapeEq last.tapes.players [true,true] && tapeEq last.tapes.labels [true,true] &&
    tapeEq last.tapes.buf [] && tapeEq last.tapes.trail [] &&
    run (time rs + 1) (boundary 2 2 3 rs.length i o) == boundary 2 2 3 0 s y .done &&
    t ≤ 20 * (rs.flatMap ordinary).length + 24 * rs.length + 2

#guard commonBits both (List.finRange 2) == proposal ([2] : List (Fin 3))
#guard commonBits miss (List.finRange 2) == [false]
#guard slots emptyHit (List.finRange 2) != slots miss (List.finRange 2)
#guard [[],[miss],[emptyHit],[lateHit],[both],[emptyHit,lateHit,both,miss]].all trial

#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.search
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.one
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.full
#print axioms ATL.Encoding.Listed.Forward.Common.Scanner.linear
end ATL.Checks.ArrivalCommonPhysical
