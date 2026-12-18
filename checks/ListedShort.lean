import ATL.Encoding.ListedStagingBalance

/-! Exhaustive executable check through 19 bits. Counts are mismatches, malformed
words, failed intersections and emitted games, in that order. -/
namespace ATL.Checks.ListedShort
open ATL.Encoding ATL.Encoding.Listed ATL.Encoding.Listed.Wire ATL.Encoding.Listed.Wire.Pull

def verifyWord (u : Word) : Bool :=
  let j := Local.executeJ u
  let w := j.work
  j.report == Pull.compile u &&
  w.copies == w.indexCells + w.labelSlots &&
  decide (w.conses ≤ w.staged) &&
  decide (w.total ≤ 13 * j.report.bits) &&
  (j.report.result != .malformed || decide (j.total ≤ 17*u.length+2))

abbrev Counts := Nat × Nat × Nat × Nat

def classify (u : Word) : Counts :=
  if !verifyWord u then (1,0,0,0)
  else match (Local.executeJ u).report.result with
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
