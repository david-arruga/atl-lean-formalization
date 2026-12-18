import ATL.Complexity.SuppliedComplete
import ATL.Complexity.HardCollect

open ATL ATL.Complexity Encoding Transducer BinaryCounter

def stopWith (b : Bool) : Machine 1 0 :=
  ⟨0,fun _ => some b,fun _ x => ⟨0,x,.stay⟩⟩

example (b : Bool) (k : Nat) (w : Word) :
    suppliedSAT (HardWriter.target (stopWith b) k w) = true ↔ b = true := by
  have h : (stopWith b).DecidesWithin (fun _ => b = true) (fun _ => 0) :=
    fun _ => ⟨0,Nat.le_refl _,b,by rw [Machine.firstHalt_zero]; rfl,Iff.rfl⟩
  exact (suppliedSAT_iff _).trans ((HardWord.correct ..).trans
    (HardReduction.transfer _ h w _ (Nat.zero_le _)))

example : ¬ SATInput.language [] := by
  rw [← show suppliedSAT [] = true ↔ SATInput.language [] from suppliedSAT_iff []]
  decide

def checkHalf (width x : Nat) : IO Unit := do
  let bs := (List.range width).map (fun i => x.testBit i)
  let tape := layout 0 bs (fun _ => .blank)
  let mut state : Internal 6 1 [] := ⟨0,0,0,tape⟩
  for _ in [:2*width+3] do
    if HardHalf.control.halt state.control then throw (IO.userError "early stop")
    let (next,output) := HardHalf.control.tick state
    if output.isSome then throw (IO.userError "unexpected emission")
    state := next
  unless state.control == done (x.testBit 0) && state.head == 0 &&
      state.input.val == 0 && state.tape 0 == .work 0 && state.tape (width+1) == .blank do
    throw (IO.userError "shift boundary")
  for i in [:width] do
    unless state.tape (i+1) == .input ((x/2).testBit i) do
      throw (IO.userError "shift digit")

def checkWord {n a : Nat} (M : Machine n a) (k : Nat) (w : Word) : IO Unit := do
  let d := HardDouble.span k w.length
  let ns := HardNames.names n a d
  let start := HardSeedMachine.word M k w
  let last := HardCompose.tree (HardGuard.rest M ns d)
  let bits := HardCollect.collect M w k
  unless start ++ last == bits && bits == HardWriter.target M k w do
    throw (IO.userError "word split")
  let some parsed := SATInput.parse bits | throw (IO.userError "parse")
  unless parsed.players == 1 && encodeFormula parsed == bits &&
      (SATInput.parse (bits ++ [false])).isNone do throw (IO.userError "round trip")
  IO.println s!"n={n} k={k} input={w} initial={start.length} remaining={last.length} total={bits.length}"

def main : IO Unit := do
  for width in [:9] do
    for x in [:2^width] do checkHalf width x
    IO.println s!"width={width} shifts={2^width}"
  for w in [[],[true],[false,true,false]] do
    for k in [:3] do
      for b in [true,false] do checkWord (stopWith b) k w
  let moving : Machine 2 0 := ⟨0,fun q => if q == 0 then none else some true,
    fun _ x => ⟨1,x,.right⟩⟩
  checkWord moving 1 [true,false]
