import ATL.Complexity.ResponseShift

namespace ATL.Checks.ResponseShift
open ATL.Complexity ATL.Complexity.FieldCell ATL.Complexity.FieldDirectory
  ATL.Complexity.DecisionLink

def one : ATL.Complexity.FieldDirectory.Row := ⟨4,1,1,by decide,by decide,true⟩
def three : ATL.Complexity.FieldDirectory.Row := ⟨4,1,3,by decide,by decide,true⟩
def blank : Int → ATL.Complexity.Symbol 21 := fun _ => .blank
def payload : Int → ATL.Complexity.Symbol 21 := fun j => if j = 8 then .input true else .blank

-- A unique successor still creates a stop, one answer and a blank terminator.
example : Call (ATL.Complexity.ResponseShift.machine false) one.start
    (tape (Complexity.DistanceErase.clean one [false]) blank) 5 false one.start
    (ATL.Complexity.ResponseShift.output one [false] blank) := by
  simpa [one] using ATL.Complexity.ResponseShift.call one blank false [] false

-- False is data, not termination: every entry is shifted and the true
-- control answer survives the same cleanup cost.
example : Call (ATL.Complexity.ResponseShift.machine true) three.start
    (tape (Complexity.DistanceErase.clean three [false,false,false]) blank) 9 true three.start
    (ATL.Complexity.ResponseShift.output three [false,false,false] blank) := by
  simpa [three] using
    ATL.Complexity.ResponseShift.call three blank false [false,false] true

example : (read (ATL.Complexity.ResponseShift.output three [false,false,false] blank 4)).1.out = none :=
  ATL.Complexity.ResponseShift.stop three _ _

example : ATL.Complexity.ResponseShift.replyCell
    (ATL.Complexity.ResponseShift.output three [false,false,false] blank 4) =
      MenuCarry.stopCell := by
  simpa [three] using
    ATL.Complexity.ResponseShift.projected_stop three [false,false,false] blank

example : (read (ATL.Complexity.ResponseShift.output three [false,false,false] blank 8)).1.out = none := by
  simpa [three] using ATL.Complexity.ResponseShift.terminator three [false,false,false] blank

example : ATL.Complexity.ResponseShift.replyCell
    (ATL.Complexity.ResponseShift.output three [false,false,false] blank 5) = .input false := by
  simpa [three] using
    ATL.Complexity.ResponseShift.projected_bit three [false,false,false] blank 0 (by decide)

-- The projected terminator can share its physical cell with following
-- input data: shifting changes only the auxiliary layer.
example : (read (ATL.Complexity.ResponseShift.output three [false,false,false] payload 8)).2 =
    .input true := by
  rw [ATL.Complexity.ResponseShift.data]
  simp [payload]

example : ATL.Complexity.ResponseShift.replyCell
    (ATL.Complexity.ResponseShift.output three [false,false,false] payload 8) = .blank := by
  simpa [three] using
    ATL.Complexity.ResponseShift.projected_terminator three [false,false,false] payload

-- At one-bit width E is the full table length, so the final shifted answer
-- may occupy B itself without touching the following cell.
example : three.start + [false,false,false].length = finish three := by
  exact ATL.Complexity.ResponseShift.last_eq_finish_of_one_bit three _ rfl rfl

end ATL.Checks.ResponseShift
