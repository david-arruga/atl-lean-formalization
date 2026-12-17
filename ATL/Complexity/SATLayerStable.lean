import ATL.Complexity.SATLayerRound

/-! Equality of consecutive scattered banks persists. At the live
row count every finite witness already has a representative. -/
namespace ATL.Complexity.SATLayerStable
open Encoding SATLive SATLayerCell SATWitnessLayers TypeElimination.Voting

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word)
local notation "rs" => rows x v
local notation "r" => List.length (rows x v)
local notation "L" => bits x e v

theorem advance (h : Nat) (eq : L h = L (h+1)) : L (h+1) = L (h+2) := by
  have same := congrArg (rows x) eq
  unfold bits at same
  rw [SATWitnessBank.restrict x v _ (sizes x e rs h).1,
    SATWitnessBank.restrict x v _ (sizes x e rs (h+1)).1] at same
  have next (n : Nat) : L (n+1) = SATScatter.scatter v
      (SATWitnessLayers.step x e rs (buffers x e rs n).1) := rfl
  rw [next h,next (h+1)]
  unfold SATWitnessLayers.step update SATWitnessChildren.child
  rw [same]

theorem fixed (h n : Nat) (eq : L h = L (h+1)) : L h = L (h+n) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [show h+(n+1) = h+1+n by omega]
    exact eq.trans (ih (h+1) (advance x e v h eq))

theorem extend {h : Nat} {i : Fin r} (w : Eventuality.Witness x.tree e rs h i) :
    Eventuality.Witness x.tree e rs (h+1) i := by
  induction w with
  | leaf a b => exact .leaf a b
  | branch a b c d f _ ih => exact .branch a b c d f ih

theorem stable : L r = L (r+1) := by
  apply congrArg (SATScatter.scatter v)
  have size := (sizes x e rs r).1
  have size' := (sizes x e rs (r+1)).1
  apply List.ext_getElem (size.trans size'.symm)
  intro k a b
  let i : Fin r := ⟨k,by omega⟩
  have eq : Eventuality.layer x.tree e rs r i = Eventuality.layer x.tree e rs (r+1) i := by
    apply Bool.eq_iff_iff.mpr
    rw [Eventuality.layer_correct,Eventuality.layer_correct]
    exact ⟨extend x e v,fun w => (Eventuality.layer_correct ..).mp
      ((Eventuality.hasWitness_iff ..).mpr ⟨_,w⟩)⟩
  rw [← layer x e rs r i,← layer x e rs (r+1) i] at eq
  simpa only [SATWitnessChildren.read,i,List.getElem?_eq_getElem a,
    List.getElem?_eq_getElem b,Option.getD_some] using eq

end ATL.Complexity.SATLayerStable
