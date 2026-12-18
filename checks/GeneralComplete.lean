import ATL.Complexity.GeneralComplete

open ATL ATL.Complexity Encoding

def check (w : Word) : IO Nat := do
  let M := FreshPrepare.machine
  let mut s := M.initial w
  for t in [:FreshPrepare.budget w.length + 1] do
    if let some ok := M.answer s.control then
      if !ok then
        unless (decodeFormula w).isNone do throw (IO.userError s!"false rejection {w}")
        return t
      unless s.head == 0 && s.tape (-1) == .blank && s.tape (-2) == .blank do
        throw (IO.userError "reset")
      let mut out : Word := []
      let mut ended := false
      for i in [:2*w.length+2] do
        match s.tape i with
        | .input b =>
          if ended then throw (IO.userError "internal blank")
          out := b :: out
        | .blank => ended := true
        | .work _ => throw (IO.userError "surviving marker")
      unless ended do throw (IO.userError "unbounded output")
      let v := out.reverse
      match decodeFormula w with
      | none =>
        unless (SATInput.parse v).isNone do throw (IO.userError s!"repaired syntax {w}")
      | some x =>
        unless v == encodeFormula x.general do throw (IO.userError s!"wrong output {w}")
      return t
    s := M.tick s
  throw (IO.userError "timeout")

def varied (k : Nat) (m : Vector Bool k) : Word :=
  encodeFormula ⟨k,3,.until m (.next m (.atom 2))
    (.disj (.neg (.atom 0)) (.always m (.atom 1)))⟩

def main : IO Unit := do
  for len in [:11] do
    let mut peak := 0
    for x in [:2^len] do
      let t ← check ((List.range len).map fun i => x.testBit i)
      peak := max peak t
    IO.println s!"bits={len} words={2^len} peak={peak}"
  for k in [0,1,2,4] do
    let mut peak := 0
    for x in [:2^k] do
      let w := varied k (Vector.ofFn fun i => x.testBit i.val)
      for v in [w,w.dropLast,w ++ [false],w ++ [false,false,false,false,false]] do
        let t ← check v
        peak := max peak t
    IO.println s!"width={k} masks={2^k} peak={peak}"
  let empty := encodeFormula ⟨0,1,.next #v[] (.atom 0)⟩
  unless generalSAT empty && !suppliedSAT empty && !tightSAT empty &&
      !generalSAT (empty ++ [true]) do throw (IO.userError "empty signature")
  IO.println "empty signature checked"
