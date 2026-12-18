import ATL.Complexity.FixedComplete

open ATL ATL.Complexity Encoding

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

example {r : Nat} (pos : 0 < r) (b : Bool) (k : Nat) (w : Word) :
    fixedSAT r (FixedMask.target r (stopWith b) k w) = true ↔ b = true := by
  have h : (stopWith b).DecidesWithin (fun _ => b = true) (fun _ => 0) :=
    fun _ => ⟨0,Nat.le_refl _,b,by rw [Machine.firstHalt_zero]; rfl,Iff.rfl⟩
  exact (FixedMask.correct pos ..).trans (HardReduction.transfer _ h w _ (Nat.zero_le _))

def checkScan (r : Nat) (w : Word) : IO Unit := do
  let M := FixedGuard.scan 0 r
  let expected := w.take (r+1) == putHeader r []
  for t in [:2*r+2] do
    let s := M.run w t
    if let some b := M.answer s.control then
      unless b == expected && (!b || (s.head == 0 && t == 2*r+1)) do
        throw (IO.userError s!"bad header result {r} {w} {t}")
      return
  throw (IO.userError "header timeout")

def checkWord {n a : Nat} (r : Nat) (M : Machine n a) (k : Nat) (w : Word) : IO Unit := do
  let d := HardDouble.span k w.length
  let ns := HardNames.names n a d
  let start := FixedBlock.word r M k w
  let seed := HardCompose.tree (HardSeed.seed M ns d w)
  let rest := FixedWire.wire r (HardGuard.rest M ns d)
  let bits := FixedMask.target r M k w
  unless start ++ seed ++ HardDeadline.negBits ++ rest == bits &&
      (r != 1 || bits == HardWriter.target M k w) do throw (IO.userError "word split")
  let some parsed := SATInput.parse bits | throw (IO.userError "parse")
  unless parsed.players == r && encodeFormula parsed == bits &&
      (SATInput.parse (bits ++ [false])).isNone do throw (IO.userError "round trip")
  IO.println s!"players={r} n={n} k={k} input={w} total={bits.length}"

def main : IO Unit := do
  for r in [:7] do
    for len in [:9] do
      for x in [:2^len] do checkScan r ((List.range len).map fun i => x.testBit i)
    IO.println s!"header={r} words=511"
  for r in [1,2,3,8] do
    let small := encodeFormula ⟨r,1,.next (Vector.replicate r false) (.atom 0)⟩
    unless fixedSAT r small && !fixedSAT (r+1) small && !fixedSAT 0 small &&
        !fixedSAT r (small ++ [true]) && !fixedSAT r small.dropLast do
      throw (IO.userError "small language")
    for w in [[],[true,false]] do
      for b in [true,false] do checkWord r (stopWith b) 1 w
    let moving : Machine 2 0 := ⟨0,fun q => if q == 0 then none else some true,
      fun _ x => ⟨1,x,.right⟩⟩
    checkWord r moving 0 [true]
