import ATL.Complexity.ATSOracleRun

/-! MC-011. The oracle is used only through Exact. For each
fixed-point step, the target bit mask is the previous complete
approximation, including when both children contain modalities. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (ok : x.Valid) (ask : Ask x) (h : Exact x ok ask)

abbrev model := (x.system ok).toModel

theorem batch_correct (c : Team x) (t : Region x) (e : Exact x ok ask) :
    InputFormula.members (batch x ask c t) =
      (model x ok).cpre (InputFormula.members c) (InputFormula.members t) := by
  funext s
  apply propext
  simpa only [batch,InputFormula.members,Vector.getElem_ofFn,Fin.eta,copy_eq] using e c t s

theorem read_top : InputFormula.members (top x) = fun _ => True := by
  funext s
  simp [top,InputFormula.members]

theorem read_step (a : Region x) :
    InputFormula.members (combine x .step a) = InputFormula.members a := by
  funext s
  simp [combine,InputFormula.members]

theorem read_keep (p a : Region x) :
    InputFormula.members (combine x (.keep p) a) =
      fun s => InputFormula.members p s ∧ InputFormula.members a s := by
  funext s
  simp [combine,InputFormula.members]

theorem read_reach (p t a : Region x) :
    InputFormula.members (combine x (.reach p t) a) =
      fun s => InputFormula.members t s ∨ (InputFormula.members p s ∧ InputFormula.members a s) := by
  funext s
  simp [combine,InputFormula.members]

include h

theorem step (c : Team x) (r : Region x) :
    InputFormula.members (rounds x ask c .step r 1).out =
      (model x ok).cpre (InputFormula.members c) (InputFormula.members r) := by
  simp only [rounds,read_step,batch_correct x ok ask _ _ h]

theorem keep (c : Team x) (p : Region x) (n : Nat) :
    InputFormula.members (rounds x ask c (.keep p) (top x) n).out =
      (model x ok).safeLayer (InputFormula.members c) (InputFormula.members p) n := by
  induction n with
  | zero => exact read_top x
  | succ n ih =>
    simp only [rounds,read_keep,batch_correct x ok ask _ _ h,ih,Game.safeLayer]

theorem reach (c : Team x) (p t : Region x) (n : Nat) :
    InputFormula.members (rounds x ask c (.reach p t) t n).out =
      (model x ok).untilLayer (InputFormula.members c)
        (InputFormula.members p) (InputFormula.members t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rounds,read_reach,batch_correct x ok ask _ _ h,ih,Game.untilLayer]
    rfl

end ATL.Complexity.ATSOracle
