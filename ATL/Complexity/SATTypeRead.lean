import ATL.Complexity.SATTypeLoop

/-! Address j of the output vector denotes the j-th big-endian mask.
The vector therefore represents the accepted masks without storing
a second copy of each mask. Expansion is a functional readout. -/
namespace ATL.Complexity.SATTypeRead
open Encoding SATCanvas SATTableCounter SATMaskTrace SATChoices SATTypeLoop SATTypeBits
open SATMaskTypes DecisionLink

def vector (s : Tape space) (n : Nat) : Word :=
  List.ofFn fun j : Fin n => ink s (cell j.val) == .input true

def decode (s : Tape space) (n : Nat) :=
  let d := SATRowInterface.expand (input s) n
  let ws := masks d.length
  (pick ws (vector s ws.length)).map (pick d)

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

def output := SATCounterLayout.physical (tape x (zero (dim x)) (flags x))

theorem length : (flags x).length = 2^(dim x) := by simp [flags,count]

theorem reads : vector (output x) (flags x).length = flags x := by
  apply List.ext_getElem
  · simp [vector]
  intro j hj hk
  have v := SATTypeBits.before x (zero (dim x)) (flags x) (cell j) (by unfold cell; omega)
  rw [get _ _ hk] at v
  simp only [vector,List.getElem_ofFn,output,ink,SATCounterLayout.physical,
    SATCounterLayout.twice]
  unfold SATTypeBits.read at v
  rw [v]
  cases (flags x)[j] <;> rfl

theorem filter_eq {α : Type} (xs : List α) (f : α → Bool) :
    pick xs (xs.map f) = xs.filter f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,pick,ih]

theorem exact_masks :
    pick (masks (dim x)) (vector (output x) (2^(dim x))) =
      SATCandidateTable.survivors x.players x.atoms (domain x) := by
  rw [← length,reads,flags,filter_eq,SATCandidateTable.survivors]
  have eq : (domain x).length = dim x := by
    rw [domain,SATRowInterface.expands,List.length_map,dim,(SATRetain.size x).1]
  rw [eq]
  rfl

theorem exact_types :
    decode (output x) B = (TypeElimination.types x.tree).map (List.map SATIntervals.payload) := by
  have e : input (output x) = SATReadRows.output x := projection x _ _
  have eq : (domain x).length = dim x := by
    rw [domain,SATRowInterface.expands,List.length_map,dim,(SATRetain.size x).1]
  unfold decode
  rw [e]
  change (pick (masks (domain x).length) (vector (output x) (masks (domain x).length).length)).map
    (pick (domain x)) = _
  rw [eq,count,exact_masks]
  change SATCandidateTable.rows x.players x.atoms (domain x) = _
  rw [domain,SATRowInterface.expands,SATCandidateTable.exact_rows]

end ATL.Complexity.SATTypeRead
