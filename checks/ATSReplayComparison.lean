import ATL.Complexity.ATSReplayDecider

/-! Differential checks on complete words and deliberately inconsistent
histories. The reference uses an integer-addressed tape and semantic poll.
The observed side executes only top edits of the composed stack program. -/
namespace ATL.Complexity.ATSOracleTape.Pipeline.Comparison
open Encoding

private def table (s : Nat) : Table 8 1 where
  start := 0
  answer q := if q.val < 6 then none else some (q.val == 6)
  instruction q x :=
    let next : Fin 8 := ⟨(q.val + 1) % 8,by omega⟩
    let j := q.val + s
    if j % 3 == 2 then .ask (if j % 2 == 0 then next else 7)
      (if j % 2 == 0 then 6 else next)
    else
      .ordinary ⟨next,if j % 2 == 0 then .work 0 else .input true,
        if j % 4 == 2 then .stay else if j % 4 == 0 then .left else .right⟩
        (if j % 3 == 1 then none else some (x == .input true || x == .work 0))

private def agrees (s d : Nat) (u : Word) : Bool := Id.run do
  let T := table s
  let P := program T d
  let mut x := P.initial u
  for _ in [:bound u.length + 1] do
    if let some b := P.answer x.control then return b == verify T d u
    x := P.tick x
  return false

private def bits (n v : Nat) : Word := (List.range n).map v.testBit

def short (k : Nat) : Bool := Id.run do
  for n in [:k+1] do
    for v in [:2^n] do
      for d in [:3] do
        if !agrees (v%6) d (bits n v) then return false
  return true

def supplied (s : Nat) : Bool := Id.run do
  for n in [:3] do
    for w in [:2^n] do
      let p := (n+2)^3
      for r in [:p] do
        for b in [:2] do
          let mask := (List.range p).map (fun i => i != r)
          let a := (List.range p).map (fun i => (i+b)%2 == 0)
          let u := ATSVerifier.prefixOf (bits n w) ++ mask ++ a ++ bits 3 (r+b)
          if !agrees s 2 u then return false
  return true

#guard short 8
#guard supplied 0
#guard supplied 1
#guard supplied 2
#guard supplied 3
#guard supplied 4
#guard supplied 5

end ATL.Complexity.ATSOracleTape.Pipeline.Comparison
