import ATL

open ATL.Complexity ClaimGame ClaimGame.Stream
private def sample : Machine 1 0 where
  start := 0
  answer _ := some true
  transition q b := ⟨q,b,.stay⟩

private def field (d x : Nat) := (List.range d).reverse.map x.testBit

def main : IO Unit := do
  for H in [1,2,3] do
    let W := 4*(H+1)
    let Q := 3+(H+1)*W*6+H*W*216
    let d := (Q-1).log2+1
    let game := input sample (sample.circle H [])
    let mut total := 0
    for q in List.finRange (ChallengeRows.count H) do
      let i := q.val % W
      let b := q.val-i
      for x in List.finRange (tripleCount 1 0) do
        let l := 3+6*(b+(i+W-1)%W)+x.val/36
        let m := 3+6*q.val+x.val/6%6
        let r := 3+6*(b+(i+1)%W)+x.val%6
        let expected := [false,true,false,true,true,true,false] ++ field d l ++ field d m ++ field d r
        let j := ChallengeRows.index q x
        let result := PremiseWriter.bits (ChallengeRows.time q) (ChallengeRows.address q) ((triples 1 0).decode x)
        unless j.val == 3+(H+1)*W*6+216*q.val+x.val && expected == result &&
            expected == (game.rows j).bits do
          throw (IO.userError s!"mismatch {H} {q.val} {x.val} {l} {m} {r}")
        total := total+1
    IO.println s!"H={H} W={W} Q={Q} d={d} rows={total}"
