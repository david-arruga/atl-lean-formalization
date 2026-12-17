import ATL.Complexity.SATEnumerate

/-! Functional view of the masked table. This identifies the consumer
to implement. Its comparison count is separate from the machine clock. -/
namespace ATL.Complexity.SATMaskTypes
open Encoding SATCanvas SATTableCounter SATRowInterface SATCandidateTable SATChoices
open SATIntervals TypeElimination

def input (v : DecisionLink.Tape space) : Base := fun i =>
  (TrackProduct.read 16 SATStamp.size (SATCounterLayout.exchange (v i))).2
def ink (v : DecisionLink.Tape space) : Ink := fun i =>
  (TrackProduct.read 16 SATStamp.size (SATCounterLayout.exchange (v i))).1

def current (v : DecisionLink.Tape space) (n : Nat) :=
  pick (expand (input v) n) (readMask (input v) (ink v) (-2) (n+2))

def labels (v : Base) (n : Nat) :=
  let w := SATReadback.bits (SATRepresentatives.original (classifiedTape v)) n
  match readHeader w with
  | none => []
  | some (k,r) =>
    match readHeader r with
    | none => []
    | some (p,_) => rows k p (expand v n)

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

theorem projection (a : Ink) (w : Word) :
    input (SATCounterLayout.physical (frame x w a)) = SATReadRows.output x := by
  funext i
  simp only [input,SATCounterLayout.physical,SATCounterLayout.twice,frame,board,
    TrackProduct.tape,TrackProduct.unpack]

theorem selected (a : Ink) (w : Word) (h : w.length = dim x) :
    current (SATCounterLayout.physical (frame x w a)) B =
      (pick (closure x.tree) w).map payload := by
  rw [current,projection,expands,transfer]
  have e : ink (SATCounterLayout.physical (frame x w a)) =
      fun i => (TrackProduct.read 16 SATStamp.size (frame x w a i)).1 := by
    funext i
    simp only [ink,SATCounterLayout.physical,SATCounterLayout.twice]
  rw [e,mask x w a h]

theorem enumeration (a : Ink) :
    (masks (dim x)).map (fun w => current (SATCounterLayout.physical (frame x w a)) B) =
      (subsets (closure x.tree)).map (List.map payload) := by
  rw [← SATChoices.ordered,List.map_map,← (SATRetain.size x).1]
  apply List.map_congr_left
  exact fun w h => selected x a w (width h)

theorem exact_types :
    labels (SATReadRows.output x) B = (types x.tree).map (List.map payload) := by
  rw [labels,restore,SATRepresentatives.restore,SATReadback.original,expands]
  simp only [encodeFormula,putFormula,readHeader_putHeader]
  exact exact_rows x.tree

theorem cost :
    let d := expand (SATReadRows.output x) B
    (work d (rules x.players x.atoms d) (masks d.length)).length ≤
      2^(4*B)*(4*(4*B)*(4*B)) := by
  dsimp only
  apply Nat.le_trans (total ..)
  have le : (expand (SATReadRows.output x) B).length ≤ 4*B := by
    rw [expands,List.length_map,← (SATRetain.size x).1]
    exact SATEnumerate.capacity x
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) le)

end ATL.Complexity.SATMaskTypes
