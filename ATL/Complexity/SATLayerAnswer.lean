import ATL.Complexity.SATLayerRead

/-! Read any completed layer at the original parent slot. The final
layer decides finite witness existence for the chosen eventuality. -/
namespace ATL.Complexity.SATLayerAnswer
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting
open SATLayerRound (stage)
open SATLayerResult (sheet lift)

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
variable (p d : Word) (i : Fin (rows x v).length)
local notation "R" => List.length (rows x v)
local notation "a" => atRow x p v d
local notation "L" => SATLayerCell.bits x e v

theorem read (cur : SATLiveChecks.Current x v d p i) :
    let s := sheet a (stage x e v o h)
    Call SATLayerRead.machine (-3) s (2*d.length+3)
      (Eventuality.layer x.tree e (rows x v) h i) (-3) s := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp cur.live
  have addr := SATWitnessBank.lookup x v e h d p i cur
  have len : d.length < (L h).length := by rw [SATLayerCell.length]; exact lt
  have hit : (L h)[d.length] = Eventuality.layer x.tree e (rows x v) h i :=
    Option.some.inj ((List.getElem?_eq_getElem len).symm.trans addr)
  have q := SATLayerRead.probe x p v d (stage x e v o h) lt
  have eq : digitAt (SATBankRound.ready x (L h) (SATTypeBits.cell d.length)) =
      .input (L h)[d.length] :=
    (SATTypeBits.before x Z (L h) _ (by unfold SATTypeBits.cell; omega)).trans
      (SATTypeBits.get _ _ len)
  unfold stage at q
  rw [SATLayerResult.bit,eq,hit] at q
  exact q

def machine := follow (lift SATLayerLoop.machine) SATLayerRead.machine

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (cur : SATLiveChecks.Current x v d p i) :
    ∃ t ≤ SATLayerLoop.budget B v.length + (2*v.length+3),
      Call machine (-3) (sheet a (stage x e v o 0)) t
        (Eventuality.hasWitness x.tree e (rows x v) i) (-3) (sheet a (stage x e v o R)) := by
  obtain ⟨_,le,z⟩ := SATLayerLoop.call x e v o pos reach atO
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp cur.live
  exact ⟨_,by omega,pass (SATLayerResult.run a z) (read x e v o R p d i cur)⟩

end ATL.Complexity.SATLayerAnswer
