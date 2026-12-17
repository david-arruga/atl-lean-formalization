import ATL.Complexity.SATLayerCheck

/-! Recover the live vector and a zero vector locally from a frozen
row. The overlay uses a physical blank for this initial workspace. -/
namespace ATL.Complexity.SATLayerSeed
open Encoding SATCanvas SATBankTape SATBankRound SATLayerTape DecisionLink

def reset (z : Symbol space) : Symbol space :=
  let p := TrackProduct.read 16 SATStamp.size z
  TrackProduct.pack (if p.1 = .blank then (.blank : Symbol 16) else .input false) p.2

variable (x : FormulaInput) (v p d : Word)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)

theorem ink (i : Int) :
    SATCanvas.paint (SATReadRows.output x) (-2) ((encodeFormula x).length+2) Z
      (SATTypeBits.bits v) i = SATTypeBits.bits v i := by
  by_cases h : i < -2
  · exact before _ _ _ _ _ _ h
  have eq (n : Nat) (j : Int) (w : Word) (a b : Ink) (e : a i = b i) :
      paint (SATReadRows.output x) j n w a i = paint (SATReadRows.output x) j n w b i := by
    induction n generalizing j w a b with
    | zero => exact e
    | succ n ih => rw [paint,paint]; apply ih; simp [put,e]
  have z : SATTypeBits.bits v i = SATLayout.clear i := by
    simp [SATTypeBits.bits,SATLayout.clear,show ¬ i ≤ -4 by omega]
  rw [eq _ _ _ _ _ z,SATTableCounter.dim,← SATSpan.capacity,SATCanvas.clean,z]

theorem clear : (fun i => reset (ready x v i)) = ready x (List.replicate v.length false) := by
  funext i
  simp only [reset,ready,SATTypeBits.tape,SATTableCounter.frame,SATCanvas.board,
    TrackProduct.tape,TrackProduct.unpack,ink]
  unfold SATTypeBits.bits
  split
  · by_cases lt : (-4-i).toNat < v.length
    · rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem (by simp [lt] :
        (-4-i).toNat < (List.replicate v.length false).length),List.getElem_replicate]
      simp
    · rw [List.getElem?_eq_none (by omega : v.length ≤ (-4-i).toNat),
        List.getElem?_eq_none (by simp; omega :
          (List.replicate v.length false).length ≤ (-4-i).toNat)]
      rfl
  · rfl

def seed (z : Symbol space) :=
  let a := SATChildView.seed z
  SATLayerTape.pair SATDirectionMark.empty (fun _ => a) (wrap (fun _ => reset a)) 0

theorem initial :
    (fun i => seed (atRow x p v d i)) = SATLayerBoundary.blank x v := by
  unfold SATLayerBoundary.blank
  rw [← clear,← SATChildView.initial x p v d]
  funext i
  simp only [seed,SATLayerTape.pair,wrap,SATDirectionTape.tape,SATDirectionMark.empty,
    SATDirectionAll.base,SATChildView.clean,SATMatrixTape.board,SATMatrixTape.pad,
    SATMatrixTape.save,SATMatrixLayout.zero,TrackProduct.joinTape,TrackProduct.tape]

end ATL.Complexity.SATLayerSeed
