import ATL.Complexity.ATSOracleLayers
import ATL.Complexity.ATSClauseTarget

/-! MC-011. The original pointed binary language retains all six
constructors. No additional syntax or well-formedness condition
is used for this upper bound. -/
namespace ATL.Complexity.ATSOracle
open Encoding
variable (x : Source) (ok : x.Valid) (ask : Ask x) (h : Exact x ok ask)

theorem read_not (p : Region x) :
    InputFormula.members (Vector.ofFn (fun s : Location x => !p[s.val])) =
      fun s => ¬ InputFormula.members p s := by
  funext s
  simp [InputFormula.members]

theorem read_or (p t : Region x) :
    InputFormula.members (Vector.ofFn (fun s : Location x => p[s.val] || t[s.val])) =
      fun s => InputFormula.members p s ∨ InputFormula.members t s := by
  funext s
  simp [InputFormula.members]

include h

theorem evaluate_correct (f : Tree x) :
    InputFormula.members (evaluate x ask f).out = (model x ok).Satisfies f.decode := by
  rw [← Model.region_eq_satisfies]
  induction f with
  | atom a =>
    funext s
    simp only [evaluate,node,plain,InputFormula.members,Vector.getElem_ofFn,Fin.eta]
    rfl
  | neg f ih =>
    simp only [evaluate,node,sequence,plain,read_not,ih,InputFormula.decode,Model.region]
  | disj f g ih jh =>
    simp only [evaluate,node,sequence,plain,read_or,ih,jh,InputFormula.decode,Model.region]
  | next c f ih =>
    simp only [evaluate,node,sequence,step x ok ask h,ih,InputFormula.decode,Model.region]
  | always c f ih =>
    simp only [evaluate,node,sequence,keep x ok ask h,ih,InputFormula.decode,Model.region]
  | «until» c f g ih jh =>
    simp only [evaluate,node,sequence,reach x ok ask h,ih,jh,InputFormula.decode,Model.region]

theorem typed (s : Location x) :
    (run x ask).out[s.val] = true ↔ (model x ok).Satisfies x.formula.decode s :=
  iff_of_eq (congrFun (evaluate_correct x ok ask h x.formula) s)

theorem run_correct :
    (run x ask).out[x.start.val] = true ↔ ATSOnWords.Holds (Listed.Wire.encode x) := by
  rw [typed x ok ask h]
  constructor
  · exact fun a => ⟨x,Listed.Wire.roundTrip x,ok,a⟩
  · rintro ⟨y,e,v,a⟩
    rw [Listed.Wire.roundTrip] at e
    cases e
    exact a

theorem decoded_correct {w : Word} (r : Listed.Wire.decode w = some x) :
    (run x ask).out[x.start.val] = true ↔ ATSOnWords.Holds w := by
  rw [(Listed.Wire.decode_iff ..).mp r]
  exact run_correct x ok ask h

end ATL.Complexity.ATSOracle
