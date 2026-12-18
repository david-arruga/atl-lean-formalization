import ATL.Complexity.ValidComplete
import ATL.Complexity.TightHard
import ATL.Encoding.Validity

open ATL ATL.Complexity Encoding

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

example {r : Nat} (pos : 0 < r) (b : Bool) (k : Nat) (w : Word) :
    fixedValid r (ValidTarget.target r (stopWith b) k w) = true ↔ b = false := by
  have h : (stopWith b).DecidesWithin (fun _ => b = true) (fun _ => 0) :=
    fun _ => ⟨0,Nat.le_refl _,b,by rw [Machine.firstHalt_zero]; rfl,Iff.rfl⟩
  change ValidSyntax.language r (ValidTarget.target r (stopWith b) k w) ↔ b = false
  rw [ValidTarget.correct pos,
    HardReduction.transfer _ h w _ (Nat.zero_le _)]
  cases b <;> decide

def checkTag (w : Word) : IO Unit := do
  let expected := do
    let (r,x) ← readHeader w
    let (p,y) ← readHeader x
    some (putHeader r (putHeader p (false :: false :: true :: y)))
  let M := ValidTag.machine 0
  let mut s := M.initial w
  for t in [:6*w.length+16] do
    if let some ok := M.answer s.control then
      unless ok == expected.isSome do throw (IO.userError s!"header {w}")
      if let some out := expected then
        unless s.head == 0 && t == 6*w.length+15 do throw (IO.userError "clock")
        for j in [:out.length+4] do
          let i : Int := (j : Int) - 2
          unless s.tape i == Machine.initialTape out i do throw (IO.userError s!"tape {w}")
      return
    s := M.tick s
  throw (IO.userError "timeout")

def checkLanguage (r : Nat) : IO Unit := do
  let x := truthInput r
  let y := encodeFormula x
  let atom := encodeFormula ⟨r,1,.atom 0⟩
  unless fixedValid r y && fixedSAT r atom && !fixedValid r atom &&
      !fixedValid r (encodeFormula x.neg) && !fixedValid (r+1) y &&
      !fixedValid 0 (encodeFormula (truthInput 0)) && !fixedValid r y.dropLast &&
      !fixedValid r (y ++ [true]) && !fixedValid r [] &&
      !fixedValid r (putHeader r [true,true]) do throw (IO.userError "validity")
  IO.println s!"validity players={r}"

def checkTarget (r : Nat) (b : Bool) (w : Word) : IO Unit := do
  let M := stopWith b
  let d := HardDouble.span 1 w.length
  let out := ValidTarget.target r M 1 w
  let rest := FixedWire.wire r (HardGuard.rest M (HardNames.names 1 0 d) d)
  let some x := SATInput.parse (FixedMask.target r M 1 w) | throw (IO.userError "source")
  unless out == ValidTarget.rows r M 1 w ++ rest && out == encodeFormula x.neg &&
      x.players == r && (SATInput.parse out).isSome do throw (IO.userError "target")
  IO.println s!"players={r} source={b} input={w} length={out.length}"

def checkSupport (b : Bool) (w : Word) : IO Unit := do
  let M := stopWith b
  let d := HardDouble.span 1 w.length
  let out := TightTarget.target M 1 w
  let rest := FixedWire.wire 1 (HardGuard.rest M (HardNames.names 1 0 d) d)
  let original := FixedMask.target 1 M 1 w
  let some x := SATInput.parse out | throw (IO.userError "tight parse")
  unless x.players == 1 && out == TightTarget.rows M 1 w ++ rest &&
      original.length < out.length && encodeFormula x == out do
    throw (IO.userError "support clause")
  IO.println s!"support source={b} input={w} extra={out.length-original.length}"

def main : IO Unit := do
  let plain := encodeFormula (truthInput 1)
  let named := encodeFormula ⟨1,1,TightPad.pad 0 (.disj (.atom 0) (.neg (.atom 0)))⟩
  unless generalSAT plain && !tightSAT plain && tightSAT named && generalSAT named &&
      !generalSAT [] && !tightSAT [] do throw (IO.userError "signature distinction")
  for b in [true,false] do
    for w in [[],[true,false]] do checkSupport b w
  for len in [:11] do
    for x in [:2^len] do checkTag ((List.range len).map fun i => x.testBit i)
    IO.println s!"length={len} words={2^len}"
  for r in [1,2,5] do
    checkLanguage r
    for b in [true,false] do
      for w in [[],[true,false]] do checkTarget r b w
