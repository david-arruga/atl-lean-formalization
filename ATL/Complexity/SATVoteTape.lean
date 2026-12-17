import ATL.Complexity.SATVoteSearch

/-! Functional readback at a live parent. All earlier cells supply
their old component even when the pending replacement differs. -/
namespace ATL.Complexity.SATVoteTape
open Encoding SATCanvas SATTableCounter SATChoices SATLive SATBankTape SATSnapshot
open SATIntervals SATRowInterface SATVoteSlots SATVoteSearch SATCounterLayout
open DecisionLink SATTypeBits

def players (s : Base) (b : Nat) :=
  let w := SATReadback.bits (SATRepresentatives.original (classifiedTape s)) b
  ((readHeader w).map Prod.fst).getD 0

def vector (t : Tape space) (d : Nat) :=
  List.ofFn fun i : Fin (2^d) => old (digitAt (t (cell i.val)))

def children (t : Tape space) (xs : List Word) :=
  pick ((masks xs.length).map (pick xs)) (vector t xs.length)

def evaluate (t : Tape space) (b : Nat) :=
  let s := SATMaskTypes.input (physical t)
  let xs := expand s b
  let ss := extract xs
  scan (players s b) ss.length ss (SATMaskTypes.current (physical t) b) (children t xs)

variable (x : FormulaInput) (v u w : Word)
local notation "B" => List.length (encodeFormula x)

theorem header : players (SATReadRows.output x) B = x.players := by
  rw [players,restore,SATRepresentatives.restore,SATReadback.original]
  simp [encodeFormula,putFormula,readHeader_putHeader]

theorem old_bits (h : Fits x v) : vector (atRow x w v u) (dim x) = v := by
  unfold Fits at h
  rw [vector,← h]
  apply Eq.trans _ List.ofFn_getElem
  apply congrArg List.ofFn
  funext i
  rw [atRow,SATBankTape.read _ _ _ _ (by unfold cell; omega),snapshot _ _ _ i.isLt]

theorem live (h : Fits x v) :
    children (atRow x w v u) (expand (SATReadRows.output x) B) =
      (rows x v).map (List.map payload) := by
  rw [children,expands,List.length_map,← (SATRetain.size x).1]
  change pick ((masks (dim x)).map _) (vector _ (dim x)) = _
  rw [old_bits _ _ _ _ h,rows,SATLive.candidates,SATChoices.transfer,List.map_map]
  simp only [Function.comp_def,SATChoices.transfer]

theorem correct (h : Fits x v) (i : Fin (rows x v).length)
    (a : SATLiveChecks.Current x v u w i) :
    evaluate (atRow x w v u) B = SATLiveChecks.next x v i := by
  obtain ⟨j,hj,e,_⟩ := SATLiveIndex.index x v a.live a.mask
  have eq : i = j := Fin.ext (a.index.trans hj.symm)
  rw [evaluate,atRow,SATMaskTypes.projection,header,compiled,
    SATMaskTypes.selected _ _ _ (width (List.mem_of_getElem? a.mask)),
    ← atRow,live _ _ _ _ h,agrees,SATLiveChecks.next,eq,e]

end ATL.Complexity.SATVoteTape
