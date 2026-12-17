import ATL.Complexity.SATLayerAnswer

/-! Enter at the temporal occurrence with a zero witness bank and
leave there with the same bank, marker and original live bits. -/
namespace ATL.Complexity.SATLayerBoundary
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerRound (stage)
open SATLayerResult (sheet lift)
open SATBankRound (ready)

def blank (x : FormulaInput) (v : Word) :=
  pair SATDirectionMark.empty (ready x v) (wrap (ready x (List.replicate v.length false)))
def start := follow (marker (SATDirectionMark.write (.input true))) (original SATLocalSweep.back)
def finish := follow (layer SATLayerReset.machine)
  (follow (job SATDirectionTape.jump) (follow (marker SATDirectionMark.seek)
    (marker (SATDirectionMark.write .blank))))

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
local notation "L" => SATLayerCell.bits x e v

theorem zero : L 0 = List.replicate v.length false := by
  apply List.ext_getElem (by rw [SATLayerCell.length,List.length_replicate])
  intro j hj _
  have lt : j < v.length := by rwa [SATLayerCell.length] at hj
  rw [List.getElem_replicate]
  have no : (L 0)[j]? = some false := by
    rw [SATLayerCell.bits,SATScatter.slot _ _ _ lt,SATWitnessLayers.buffers]
    cases q : (List.replicate (rows x v).length false)[SATScatter.rank v j]? with
    | none => simp
    | some b =>
      obtain ⟨_,hb⟩ := List.getElem?_eq_some_iff.mp q
      rw [List.getElem_replicate] at hb
      simp [← hb]
  exact Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans no)

theorem enter (atO : SATSite.At x o (SATWitnessPort.target x e).2) :
    Call start o (blank x v) (1+(o+4)) true (-3) (stage x e v o 0) := by
  have p := pin (ready x v) (wrap (ready x (List.replicate v.length false)))
    (SATDirectionMark.put o true)
  have := Nat.le_trans atO.bounds.1 atO.bounds.2
  have q := SATLocalSweep.restore x (SATMembership.ink x Z (SATTypeBits.bits v)) o
    (by omega) (by omega)
  rw [SATLocalRead.home,SATQueryTape.clean,show ((o : Int)+3).toNat+1 = o+4 by omega] at q
  rw [stage,zero]
  exact pass p (SATLayerTape.live o _ q)

theorem leave :
    Call finish (-3) (stage x e v o h) (2*v.length+3+(3+(o+1+1))) true o (blank x v) := by
  let z := ready x (List.replicate v.length false)
  have p := SATLayerReset.call x Z (L h)
  rw [SATLayerCell.length] at p
  have q := active o (ready x v) (SATDirectionTape.advance SATDirectionMark.empty
    SATMatrixLayout.zero (SATChildView.clean z))
  have r := pin (ready x v) (wrap z) (SATDirectionMark.find o true)
  have s := pin (ready x v) (wrap z) (SATDirectionMark.clear o true)
  exact pass (working o (ready x v) p) (pass q (pass r s))

end ATL.Complexity.SATLayerBoundary
