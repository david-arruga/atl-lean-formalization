import ATL.Complexity.SATPrepare

/-! Independent token boundaries and a concrete reverse pass over the
resulting tape. No instruction encoder computes the expected positions. -/
open ATL.Complexity ATL.Encoding

private def bits (s : String) : Word := s.toList.map (· == '1')

private def check (w : Word) (expected : Option (List Nat)) : IO Unit := do
  let m := SATPrepare.machine
  let mut c := m.initial w
  let mut t := 0
  let mut lo := 0
  let mut hi := 0
  let limit := min 150000 (SATPrepare.budget w.length)
  while t < limit && (m.answer c.control).isNone do
    c := m.tick c
    lo := min lo c.head
    hi := max hi c.head
    t := t+1
  unless m.answer c.control == some expected.isSome do
    throw (IO.userError s!"decision at {w}")
  let some js := expected | return
  unless c.head == w.length do throw (IO.userError "wrong end cursor")
  for j in [:(hi-lo).toNat+1] do
    let i := lo+j
    let (mark,cell) := BitTrack.read (c.tape i)
    let orig := if i == -2 then Symbol.input true else if i == -1 then .input false
      else Machine.initialTape w i
    unless cell == orig && mark == js.any (fun n => i == n) do
      throw (IO.userError s!"cell {i}")
  let walk := ReverseRoute.walk
  let mut v := Config.mk walk.start c.head c.tape
  let d := w.length+5+3*js.length
  for _ in [:d] do
    unless (walk.answer v.control).isNone do throw (IO.userError "early stop")
    v := walk.tick v
  unless walk.answer v.control == some true && v.head == -3 do
    throw (IO.userError "reverse traversal")
  for j in [:(hi-lo).toNat+1] do
    unless v.tape (lo+j) == c.tape (lo+j) do throw (IO.userError "changed mark")
  IO.println s!"bits={w.length} starts={js} prepare={t} walk={d}"

def main : IO Unit := do
  let sig := "1101110"
  let a := "00010"
  let x := "01100" ++ a
  check (bits ("1010" ++ "0000")) (some [4])
  check (bits (sig ++ "010" ++ x ++ x)) (some [7,10,15,20,25])
  check (bits (sig ++ "10101" ++ "001" ++ a ++ "10011" ++ a)) (some [7,12,15,20,25])
  check (bits ("11110111110" ++ "0111010" ++ "000100")) (some [11,18])
  for bad in ["","111","0100000","1000000",sig ++ "00011",sig ++ "110",
              sig ++ "0110",sig ++ "010" ++ x,sig ++ a ++ "0"] do
    check (bits bad) none
  IO.println "rejected=9"
