import ATL

/-! Regression for the entire game word at H = 1. Compare a hand-numbered
table with the encoder and the three blocks used by the writer. This does
not execute the transducer. -/
open ATL.Complexity ATL.Encoding ClaimGame ClaimGame.Stream

private def sample (b : Bool) : Machine 1 0 where
  start := 0
  answer _ := some b
  transition q s := ⟨q,s,.stay⟩

private def field (x : Nat) := (List.range 11).reverse.map x.testBit
private def unary (x : Nat) := List.replicate x true ++ [false]

private def expected (b : Bool) (w : Word) : Word :=
  let headers := unary 2 ++ unary 1 ++ unary 1827 ++ field 0
  let root := [false] ++ unary 24 ++ unary 1 ++
    (List.range 24).flatMap fun j => field (if b then 52+2*j else 2)
  let sinks := [true] ++ unary 1 ++ unary 1 ++ field 1 ++ [false] ++ unary 1 ++ unary 1 ++ field 2
  let head := if w.isEmpty then 1 else if w == [false] then 3 else 5
  let rows := (List.range 96).flatMap fun j =>
    [false] ++ unary 216 ++ unary 1 ++ (List.range 216).flatMap fun x =>
      if j < 48 then field (if j%6 == (if j < 6 then head else 0) then 1 else 2)
      else field (if x/6%6 == j%6 then 99+216*(j/6-8)+x else 2)
  let challenges := (List.range 1728).flatMap fun j =>
    let i := j/216
    let x := j%216
    [false] ++ unary 1 ++ unary 3 ++ field (3+6*((i+7)%8)+x/36) ++
      field (3+6*i+x/6%6) ++ field (3+6*((i+1)%8)+x%6)
  headers ++ root ++ sinks ++ rows ++ challenges ++ payload

def main : IO Unit := do
  for b in [true,false] do
    for w in [[],[true],[false]] do
      let D := sample b
      let word := expected b w
      let blocks := SeedBlock.bits D 1 w ++ ClaimBlock.bits D 1 ++ ChallengeBlock.bits 1 0 1
      unless word.length == 320527 && word == encodeGame (instanceAt D 0 w) &&
          word == word.take 2168 ++ blocks ++ payload do
        throw (IO.userError s!"mismatch {b} {w} {word.length}")
      IO.println s!"answer={b} input={w} length={word.length}"
