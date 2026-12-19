import ATL.Encoding.ListedRequestComparison

/-! Exhaustive executable check through 19 bits. Counts are mismatches, malformed
words, failed intersections and emitted games, in that order. -/
namespace ATL.Checks.ListedShort
open ATL.Encoding ATL.Encoding.Listed ATL.Encoding.Listed.Wire ATL.Encoding.Listed.Wire.Pull

def verifyWord (u : Word) (j : Local.Receipt) : Bool :=
  let prepared := Header.execute u
  let w := j.work
  let a := Schedule.execute .direct u
  let b := Schedule.execute .buffered u
  a.1 == prepared && b.1 == prepared &&
  a.2.internal.isEmpty && b.2.internal == a.2.external &&
  b.2.external.length == a.2.pairs && decide (b.2.pairs ≤ u.length) &&
  a.2.external.isEmpty == (j.report.result == .malformed) &&
  Directory.executeFlat u == prepared && prepared.1 == j && decide (prepared.2 ≤ 4*u.length) &&
  j.report == Pull.compile u &&
  w.copies == w.indexCells + w.labelSlots &&
  decide (w.conses ≤ w.staged) &&
  decide (w.total ≤ 13 * j.report.bits) &&
  (j.report.result != .malformed || decide (j.total ≤ 17*u.length+2))

abbrev Counts := Nat × Nat × Nat × Nat

def classify (u : Word) : Counts :=
  let j := Local.executeJ u
  if !verifyWord u j then (1,0,0,0)
  else match j.report.result with
    | .malformed => (0,1,0,0)
    | .invalidIntersection => (0,0,1,0)
    | .emitted _ => (0,0,0,1)

def combine (x y : Counts) : Counts :=
  (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)

def checkAll : Nat → Word → Counts
  | 0, u => classify u
  | n+1, u => combine (classify u)
    (combine (checkAll n (false :: u)) (checkAll n (true :: u)))

/-- info: (0, 1048525, 38, 12) -/
#guard_msgs in
#eval checkAll 19 []

end ATL.Checks.ListedShort
