import ATL.Complexity.NextDecision

/-! Independent oracle for three 2-by-3 action tables. The last player
varies fastest. The short-word check enumerates all lengths through ten. -/
open ATL.Complexity ATL.Encoding

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def run {n a : Nat} (M : Machine n a) (w : Word) (expected : Bool) : IO Nat := do
  let mut c := M.initial w
  let mut t := 0
  while t < 300000 && (M.answer c.control).isNone do
    c := M.tick c
    t := t+1
  unless M.answer c.control == some expected do
    throw (IO.userError s!"bad answer on {w.length} bits after {t} ticks")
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
        let w := unary 2 ++ unary 1 ++ unary 2 ++ [false,false] ++ row ++ [true] ++ row ++
          word 3 3 ++ [a,b] ++ atom
        let some x := decodeGame w | throw (IO.userError "bad shape")
        let expected := if shape == 0 then a else if shape == 1 then b else a && b
        unless x.check == expected do throw (IO.userError s!"bad oracle {shape} {a} {b}")
        let t ← run NextDecision.machine w expected
        count := count+1
        peak := max peak t
        if expected then yes := yes+1
  let mut invalid := 0
  for d in [:11] do
    for j in [:2^d] do
      let w := word d j
      unless (decodeGame w).isNone do throw (IO.userError "canonical short word")
      let _ ← run NextDecision.machine w false
      invalid := invalid+1
  IO.println s!"matrix={count} yes={yes} peak={peak} short={invalid}"
