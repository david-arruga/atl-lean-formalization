import ATL.Complexity.HardWriter

open ATL ATL.Complexity Encoding HardWriter

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ z => ⟨0,z,.stay⟩⟩

example (b : Bool) (k : Nat) (w : Word) :
    SATInput.language (target (stopWith b) k w) ↔ b = true := by
  have h : (stopWith b).DecidesWithin (fun _ => b = true) (fun _ => 0) :=
    fun _ => ⟨0,Nat.le_refl _,b,by rw [Machine.firstHalt_zero]; rfl,Iff.rfl⟩
  exact (HardWord.correct ..).trans (HardReduction.transfer _ h w _ (Nat.zero_le _))

def checkWord (w : Word) (k : Nat) (b : Bool) : IO Unit := do
  let bits := target (stopWith b) k w
  let some x := SATInput.parse bits | throw (IO.userError "parse")
  unless x.players == 1 && encodeFormula x == bits do
    throw (IO.userError "round trip")
  unless (SATInput.parse (bits ++ [false])).isNone &&
      (SATInput.parse bits.dropLast).isNone do
    throw (IO.userError "word boundary")
  let d := (w.length+2)^k+w.length+2
  let width := indexWidth x.atoms
  let r := HardWord.dimension 1 0 d
  let payload := (HardReduction.encode (stopWith b) w ((w.length+2)^k)).payloadBits width
  unless x.atoms == 2*d+11 && bits.length == 3+x.atoms+payload &&
      payload ≤ 220*r*r*(width+20) && bits.length ≤ 221*r^3 &&
      bits.length ≤ HardPolynomial.coefficient 1 0 * (w.length+2)^(max k 1 * 3) do
    throw (IO.userError "length")
  IO.println s!"n={w.length} k={k} answer={b} atoms={x.atoms} width={width} bits={bits.length}"

def main : IO Unit := do
  for w in [[],[true],[false,true,false]] do
    for k in [:3] do
      for b in [true,false] do
        checkWord w k b
