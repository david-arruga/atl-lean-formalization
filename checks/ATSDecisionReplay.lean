import ATL.Complexity.ATSDecisionReplay
import ATL.Encoding.ListedRaw

namespace ATL.Complexity.ATSDecision.ReplayTests
open Encoding Listed
def w := Wire.encode Raw.x
def first : ATSService.Oracle := fun _ => false
def second : ATSService.Oracle := fun u => u.isEmpty
def third : ATSService.Oracle := fun u => u.length == 1000

#guard first [] != second []
#guard queries first w == queries second w
#guard work first w == work second w
#guard accept first w == accept second w
#guard queries first w != queries third w
#guard (queries first w).length == 4
#guard (queries third w).length == 2
#guard (queries first w).all fun u => u.length ≤ ATSService.bitCap w.length
#guard (queries third w).all fun u => u.length ≤ ATSService.bitCap w.length

example : accept first w = accept second w ∧ work first w = work second w ∧
    queries first w = queries second w := by
  apply replay
  intro u m
  have t : (queries first w).all (fun v => !v.isEmpty) = true := by decide
  have a := List.all_eq_true.mp t u m
  simp only [first,second,Bool.not_eq_true'] at *
  exact a.symm

example : Accurate first [] := by
  intro u h
  have e : queries first [] = [] := by decide
  rw [e] at h
  contradiction

end ATL.Complexity.ATSDecision.ReplayTests
