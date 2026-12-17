import ATL.Complexity.SATEnd

/-! Enter the endpoint machine separately at every expected mark on
the actual prepared tape. Reuse its returned tape for the next query. -/
open ATL.Complexity ATL.Encoding

private def check (body : String) (ranges : List (Nat × Nat)) : IO Unit := do
  let w := ("1101110" ++ body).toList.map (· == '1')
  let pre := SATPrepare.machine
  let mut c := pre.initial w
  let mut t := 0
  while t < 100000 && (pre.answer c.control).isNone do
    c := pre.tick c
    t := t+1
  unless pre.answer c.control == some true do throw (IO.userError "preparation")
  let m := SATEnd.machine
  let mut s := c.tape
  let mut total := 0
  let mut inner := 0
  for (i,b) in ranges do
    unless (BitTrack.read (s i)).1 do throw (IO.userError s!"missing mark at {i}")
    let mut q := Config.mk m.start (i : Int) s
    let mut d := 0
    let mut lo := q.head
    let mut hi := q.head
    while d < min 100000 (SATEnd.budget w.length) && (m.answer q.control).isNone do
      q := m.tick q
      lo := min lo q.head
      hi := max hi q.head
      d := d+1
    unless m.answer q.control == some true && q.head == b do
      throw (IO.userError s!"start={i} expected={b} actual={q.head}")
    for j in [:(hi-lo).toNat+1] do
      unless q.tape (lo+j) == c.tape (lo+j) do throw (IO.userError "tape changed")
    if b < w.length then
      unless (BitTrack.read (q.tape b)).1 do throw (IO.userError "missing next mark")
      inner := inner+1
    s := q.tape
    total := total+d
  IO.println s!"bits={w.length} queries={ranges.length} internal={inner} ticks={total}"

def main : IO Unit := do
  let a := "00010"
  let x := "01100" ++ a
  let g := "10001" ++ a
  check ("001001" ++ a) [(7,18),(10,18),(13,18)]
  check ("010" ++ x ++ x) [(7,30),(10,20),(15,20),(20,30),(25,30)]
  check ("010" ++ g ++ "01101" ++ g)
    [(7,35),(10,20),(15,20),(20,35),(25,35),(30,35)]
  check ("10110" ++ g ++ a) [(7,27),(12,22),(17,22),(22,27)]
  check ("010010" ++ a ++ a ++ "010" ++ a ++ a)
    [(7,36),(10,23),(13,18),(18,23),(23,36),(26,31),(31,36)]
