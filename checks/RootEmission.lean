import Std
import ATL.Complexity.RootComplete
open ATL.Complexity ATL.Complexity.Adjacent ATL.Complexity.ClaimGame

/-! Optional native experiment on the smallest horizon. Cache deterministic commands by
control, input position and work symbol. The expected fields use explicit integers. -/
private def check (label : String) (extra : List Bool) (wide : Bool)
    {r : Nat} (m : Transducer r 1) : IO Unit := do
  let w : List Bool := []
  let c := 12
  let moves := 24
  let n := 1
  let k := 0
  let mut cache : Std.HashMap Nat (Command r 1) := {}
  let mut ctrl := m.start
  let mut pos : Transducer.Position w := 0
  let mut head := 0
  let mut tape : Array (Symbol 1) := #[.blank]
  let mut old := #[]
  let mut bits := #[]
  let mut ticks := 0
  let q := stateCount n 0 (Stream.deadline k w.length)
  for _ in [:100000000] do
    let s := (tape[head]?).getD .blank
    let code := match s with
    | .blank => 0
    | .input false => 1
    | .input true => 2
    | .work _ => 3
    let key := (ctrl.val * (w.length+2) + pos.val)*4+code
    let mut cmd := cache[key]?
    if cmd.isNone then
      if m.halt ctrl then break
      let fresh := m.transition ctrl (Transducer.read w pos) s
      cache := cache.insert key fresh
      cmd := some fresh
    let some d := cmd | throw (IO.userError "missing")
    tape := tape.set! head d.write
    head := Transducer.move head d.workMove
    if head == tape.size then tape := tape.push .blank
    pos := Transducer.shift pos d.inputMove
    ctrl := d.target
    if let some bit := d.emit then
      bits := bits.push bit
      if bits.size == 5 then old := tape
    ticks := ticks+1

  let expected := [true,true,false,true,false] ++ List.replicate q true ++ [false] ++
    List.replicate (ATL.Encoding.indexWidth q) false ++ [false] ++ List.replicate moves true ++
    [false,true,false] ++ extra
  let expectedTape := if wide then
      old ++ #[Symbol.work 0] ++ Array.replicate c (.input false) ++ #[.blank]
    else old
  unless q == 1827 && old.size == 72 && Stream.ceiling n 0 (Stream.deadline k w.length) < 2^widthAt c w &&
    m.halt ctrl && tape == expectedTape && bits.toList == expected &&
    head == offset c (if wide then 5 else 4) w && pos.val == 0 do
    throw (IO.userError s!"fail {label} {ticks} {bits.size} {tape.size}")
  IO.println s!"{label} bits={bits.size} ticks={ticks} peak={tape.size}"

private def sample (ans : Option Bool) : Machine 1 0 where
  start := 0
  answer _ := ans
  transition q b := ⟨q,b,.stay⟩

private def encode (x : Nat) := (List.range 11).reverse.map x.testBit

def main : IO Unit := do
  let extra := (List.range 8).flatMap fun j =>
    (List.range 3).flatMap fun s => encode (52+6*j+2*s)
  check "uniform yes" extra true (RootComplete.machine (sample (some true)) 12 0)
  for ans in [none, some false, some true] do
    let D := sample ans
    check s!"first {ans}" (encode (if ans == some true then 52 else 2)) false
      (RootTarget.machine 1 0 12 0 (RootChoice.choose D 0 0 0 0))
