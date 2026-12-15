import ATL.Complexity.ProgramMarks

/-! Independent binary fixtures for whole-input validation and indexing.
Run the actual tick function. The observed counts are diagnostics only. -/
open ATL.Complexity ATL.Encoding

private def bits (s : String) := s.toList.map (· == '1')

private def runTrial {n a : Nat} (m : Machine n a) (limit : Nat) (w : Word)
    (ok : Bool) (inspect : Config n a → Int → Int → IO Unit) : IO Nat := do
  let mut c := m.initial w
  let mut ticks := 0
  let mut lo := 0
  let mut hi := 0
  while ticks < limit && (m.answer c.control).isNone do
    c := m.tick c
    ticks := ticks+1
    lo := min lo c.head
    hi := max hi c.head
  unless m.answer c.control == some ok do throw (IO.userError s!"answer at {w}")
  if ok then inspect c lo hi
  return ticks

private def validate (w : Word) (ok : Bool) : IO Nat := do
  unless GameScan.valid w == ok do throw (IO.userError s!"reference at {w}")
  runTrial WordValidator.machine (WordValidator.time w.length) w ok fun c lo hi => do
    unless c.head == 0 do throw (IO.userError "wrong validation cursor")
    for j in [:(hi-lo).toNat+1] do
      let i := lo+j
      unless c.tape i == Machine.initialTape w i do
        throw (IO.userError s!"validation changed cell {i}")

private def indexed (front : Word) (fields : List Word) : IO Unit := do
  let w := front ++ fields.flatten
  let mut starts := []
  let mut i := front.length
  for f in fields do
    starts := i :: starts
    i := i+f.length
  let expected := starts
  let t ← validate w true
  let u ← runTrial ProgramMarks.prepare (223*(w.length+5)^6) w true fun c lo hi => do
    unless c.head == w.length do throw (IO.userError "wrong indexing cursor")
    let mut found := []
    for j in [:(hi-lo).toNat+1] do
      let i := lo+j
      let (marked,x) := BitTrack.read (c.tape i)
      if marked then
        if i < 0 then throw (IO.userError "negative mark")
        found := i.toNat :: found
      let orig := Machine.initialTape (a := 9) (AuxHeader.aux ++ w) (i+2)
      unless x == orig do throw (IO.userError s!"indexing changed cell {i}")
    unless found == expected do throw (IO.userError s!"marks {found}, expected {expected}")
  IO.println s!"bits={w.length} front={front.length} validTicks={t} prepTicks={u} starts={expected} truth={modelCheck w}"

private def perturb : IO Unit := do
  let base := bits "10101001100"
  let atom := bits "0000"
  let two := bits "11010110001101110000111110101"
  let three := bits "101110111010" ++ (List.replicate 3 (bits "0011010")).flatten
  let mut cuts := 0
  let mut flips := 0
  let mut ac := 0
  let mut af := 0
  let mut mx := 0
  for w in [base++atom,base++bits "001"++atom,base++bits "010"++atom++atom,
        base++bits "10001011"++atom++bits "001"++atom,two++bits "01110"++atom,
        two++bits "01101"++atom,three++bits "00010"] do
    for i in [:w.length] do
      for mode in [false,true] do
        let z := if mode then w.modify i Bool.not else w.take i
        let ok := GameScan.valid z
        unless ok == (decodeGame z).isSome do throw (IO.userError "decoder")
        let _ ← validate z ok
        let t ← runTrial ProgramMarks.prepare (223*(z.length+5)^6) z ok (fun c _ _ => do
          unless c.head == z.length do throw (IO.userError "cursor"))
        mx := max mx t
        if mode then
          flips := flips+1
          if ok then af := af+1
        else
          cuts := cuts+1
          if ok then ac := ac+1
  IO.println s!"cuts={cuts} accepted={ac} flips={flips} accepted={af} maxPrep={mx}"

def main (args : List String) : IO Unit := do
  if args == ["--mutate"] then return ← perturb
  let mut count := 0
  for n in [:11] do
    for v in [:2^n] do
      let w := (List.range n).reverse.map v.testBit
      let _ ← validate w false
      count := count+1
  IO.println s!"short={count}"
  let base := bits "10101001100"
  let atom := bits "0000"
  indexed base [atom]
  indexed base [bits "001",atom]
  indexed base [bits "010",atom,atom]
  indexed base [bits "1000",bits "1011",atom,bits "001",atom]
  let two := bits "11010110001101110000111110101"
  indexed two [bits "01110",atom]
  indexed two [bits "01101",atom]
  let three := bits "101110111010" ++ (List.replicate 3 (bits "0011010")).flatten
  indexed three [bits "00010"]
  for w in [base,base ++ bits "110",base ++ bits "111",base ++ bits "0001",
      base ++ atom ++ atom,base ++ bits "010" ++ atom,base ++ bits "011",
      base ++ bits "1000",three ++ bits "00011",two ++ bits "0111",
      three.take (three.length-1),three.dropLast.dropLast ++ bits "11"] do
    let _ ← validate w false
    let _ ← runTrial ProgramMarks.prepare (223*(w.length+5)^6) w false (fun _ _ _ => pure ())
  IO.println "invalid fixtures=12"
