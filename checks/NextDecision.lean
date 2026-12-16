import ATL.Complexity.NextDecision

/-! Feed the total machine actual binary tapes. The independent Boolean
oracle uses the parsed semantic checker and a separately specified policy.
The operational cap below is a diagnostic timeout, not a time theorem. -/
open ATL.Complexity ATL.Encoding

example : Machine 630 224857776 := RegionNext.machine
example : Machine 6017 224857776 := NextDecision.machine

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v
private def nextOp (b : Bool) (w : Word) := word 3 3 ++ [b] ++ w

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
  let mut reject := 0
  let mut invalid := 0
  for q in [1,2,3] do
    let d := indexWidth q
    let rows := (List.range q).flatMap fun s =>
      let destinations := if q == 3 then [s,(s+1)%q,s] else [(s+1)%q]
      [s%2 == 1] ++ unary destinations.length ++ destinations.flatMap (word d)
    let game := unary 1 ++ unary 1 ++ unary q ++ word d 0 ++ rows
    let a := nextOp true atom
    let b := nextOp false atom
    for f in [atom,neg atom,a,b,nextOp true a,neg (nextOp false a),
        either a (nextOp true (neg atom)),nextOp false (either a (neg b))] do
      let w := game ++ f
      let some x := decodeGame w | throw (IO.userError "bad fixture")
      let t ← run NextDecision.machine w x.check
      unless t ≤ NextDecision.time w.length do throw (IO.userError "time")
      if q == 2 && f == a && !x.check then throw (IO.userError "overwrite witness")
      count := count+1
      if x.check then yes := yes+1
      peak := max peak t
    for f in [word 3 4 ++ [true] ++ either atom (neg atom),
        word 3 5 ++ [false] ++ atom ++ neg atom] do
      let w := game ++ f
      let some x := decodeGame w | throw (IO.userError "bad rejection fixture")
      unless x.check do throw (IO.userError "expected true outside fragment")
      let _ ← run NextDecision.machine w false
      reject := reject+1
    for w in [game,game ++ [true,true,true],game ++ a ++ atom,game ++ a.dropLast] do
      unless (decodeGame w).isNone do throw (IO.userError "expected malformed word")
      let _ ← run NextDecision.machine w false
      invalid := invalid+1
  let _ ← run NextDecision.machine [] false
  IO.println s!"supported={count} yes={yes} peak={peak} excluded={reject} malformed={invalid+1}"
