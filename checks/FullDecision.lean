import ATL.Complexity.FullDecision

/-! Raw-word differential tests. On the cycle, a controller can stay
forever when branching is enabled. Its opponent can do the same.
A false guard at the goal distinguishes strong until at time zero. -/
open ATL.Complexity ATL.Encoding

example : Machine 7504 5396586696 := FullDecision.machine

private def unary (n : Nat) := List.replicate n true ++ [false]
private def word (n k : Nat) := (List.range n).reverse.map k.testBit
private def atom : Word := [false,false,false,false]
private def neg (w : Word) := word 3 1 ++ w
private def either (w v : Word) := word 3 2 ++ w ++ v
private def op (k : Nat) (b : Bool) (w : Word) := word 3 k ++ [b] ++ w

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
  let mut bad := 0
  for q in [1,2,3] do
    let d := indexWidth q
    for branch in [false,true] do
      let rows := (List.range q).flatMap fun s =>
        let dest := if branch then [s,(s+1)%q] else [(s+1)%q]
        [s+1 == q] ++ unary dest.length ++ dest.flatMap (word d)
      for start in [:q] do
        let game := unary 1 ++ unary 1 ++ unary q ++ word d start ++ rows
        for full in [false,true] do
          let goal := start+1 == q
          let reach := op 5 full (neg atom ++ atom)
          let safe := op 4 full (neg atom)
          let can := goal || full || !branch
          let avoid := !goal && full && branch
          let mut tests := [(reach,can),(safe,avoid)]
          if start == 0 then
            -- A false guard everywhere permits exactly the immediate goal.
            let impossible := neg (either atom (neg atom))
            tests := tests ++ [(op 5 full (impossible ++ atom),goal),
              (either safe reach,avoid || can),
              (op 4 false reach,full || !branch || q == 1),
              (op 3 true (op 5 full (neg atom ++ atom)),can || q == 2)]
          for (f,expected) in tests do
            let w := game ++ f
            let some x := decodeGame w | throw (IO.userError "bad fixture")
            unless x.check == expected do throw (IO.userError s!"oracle {q} {branch} {full} {f}")
            let t ← run FullDecision.machine w expected
            if expected then yes := yes+1
            count := count+1
            peak := max peak t
          for w in [game ++ reach.dropLast,game ++ safe ++ atom] do
            unless (decodeGame w).isNone do throw (IO.userError "expected malformed")
            let _ ← run FullDecision.machine w false
            bad := bad+1
  let _ ← run FullDecision.machine [] false
  IO.println s!"valid={count} yes={yes} peak={peak} malformed={bad+1}"
