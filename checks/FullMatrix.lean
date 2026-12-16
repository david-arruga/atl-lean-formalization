import ATL.Complexity.FullDecision

/-! Both states share one two-by-three move table. A coalition can
force the goal from zero iff it can maintain it from one. Test all masks. -/
open ATL.Complexity ATL.Encoding

example : Machine 7504 5396586696 := FullDecision.machine

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v

private def run {n a : Nat} (M : Machine n a) (w : Word) (expected : Bool) : IO Nat := do
  let mut c := M.initial w
  let mut t := 0
  while t < 300000 && (M.answer c.control).isNone do
    c := M.tick c
    t := t+1
  unless M.answer c.control == some expected && t ≤ FullDecision.time w.length do
    throw (IO.userError s!"unexpected halt on {w} after {t} ticks")
  return t

def main : IO Unit := do
  let mut count := 0
  let mut yes := 0
  let mut peak := 0
  for shape in [:3] do
    let table := (List.range 6).map fun j =>
      if shape == 0 then decide (j ≥ 3) else if shape == 1 then j%3 == 1 else j%2 == 1
    let row := unary 2 ++ unary 3 ++ table
    for a in [false,true] do
      for b in [false,true] do
        let expected := if shape == 0 then a else if shape == 1 then b else a && b
        let op := fun (k : Nat) (w : Word) => word 3 k ++ [a,b] ++ w
        let reach := op 5 (neg atom ++ atom)
        let impossible := neg (either atom (neg atom))
        for (start,f) in [(true,op 4 atom),(false,reach),(false,either reach impossible)] do
          let w := unary 2 ++ unary 1 ++ unary 2 ++ [start,false] ++ row ++ [true] ++ row ++ f
          let some x := decodeGame w | throw (IO.userError "bad shape")
          unless x.check == expected do throw (IO.userError "oracle")
          let t ← run FullDecision.machine w expected
          count := count+1
          peak := max peak t
          if expected then yes := yes+1
  IO.println s!"matrix={count} yes={yes} peak={peak}"
