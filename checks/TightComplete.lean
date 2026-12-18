import ATL.Complexity.TightComplete

open ATL ATL.Complexity Encoding

def verify {n : Nat} (M : Machine n 21) (init : Config n 21)
    (bound : Nat) (w : Word) (expected : Option Word) : IO Nat := do
  let mut s := init
  for t in [:bound+1] do
    if let some ok := M.answer s.control then
      unless ok == expected.isSome do throw (IO.userError s!"validation {w}")
      if let some v := expected then
        unless s.head == 0 do throw (IO.userError "head")
        for j in [:w.length+6] do
          let i : Int := (j : Int) - 3
          unless s.tape i == Machine.initialTape v i do
            throw (IO.userError s!"cell {i} on {w}")
      return t
    s := M.tick s
  throw (IO.userError s!"timeout {w}")

def masks (k a b : Nat) : FormulaInput :=
  let v := Vector.ofFn (n := k) fun i => a.testBit i.val
  let u := Vector.ofFn (n := k) fun i => b.testBit i.val
  ⟨k,3,.disj (.next v (.atom 2)) (.until u (.neg (.atom 1)) (.always v (.atom 0)))⟩

def full (w : Word) : IO Nat :=
  verify ExactPrepare.machine (ExactPrepare.machine.initial w) (ExactPrepare.cost w.length) w
    ((SATInput.parse w).map fun x => encodeFormula x.tight)

def main : IO Unit := do
  for k in [1,2,3,4] do
    let mut peak := 0
    for a in [:2^k] do
      for b in [:2^k] do
        let x := masks k a b
        let w := encodeFormula x
        let M := ExactControl.machine
        let t ← verify M ⟨M.start,w.length,SATIndex.result x⟩
          (ExactRun.cost w.length) w (some (encodeFormula x.tight))
        peak := max peak t
    IO.println s!"width={k} pairs={4^k} peak={peak}"
  for len in [:9] do
    for i in [:2^len] do
      let _ ← full ((List.range len).map fun j => i.testBit j)
    IO.println s!"bits={len} words={2^len}"
  for x in [masks 5 2 8,masks 4 15 15,masks 3 0 0,masks 0 0 0] do
    let w := encodeFormula x
    let t ← full w
    let _ ← full w.dropLast
    let _ ← full (w ++ [true])
    IO.println s!"players={x.players} kept={x.tight.players} ticks={t}"
  let a := encodeFormula ⟨2,1,.next #v[false,false] (.atom 0)⟩
  let b := encodeFormula ⟨2,1,.next #v[false,true] (.atom 0)⟩
  unless !tightSAT a && generalSAT a && tightSAT b do throw (IO.userError "support")
  IO.println "empty and singleton support checked"
