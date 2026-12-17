import ATL.Complexity.SATLocalFilter

/-! A bit vector indexed by subset order. Its first bit sits at −4.
The blank at −3 separates the output from the membership counter. -/
namespace ATL.Complexity.SATTypeBits
open Encoding SATCanvas SATTableCounter SATChoices SATReadRows

def cell (j : Nat) : Int := -4-j
def bits (v : Word) : Ink := fun i =>
  if i ≤ -4 then (v[(-4-i).toNat]?.map Symbol.input).getD .blank else .blank

theorem nil : bits [] = SATLayout.clear := by
  funext i
  simp [bits,SATLayout.clear]

theorem get (v : Word) (j : Nat) (lt : j < v.length) :
    bits v (cell j) = .input v[j] := by
  simp [bits,cell,show (-4-(-4-(j : Int))).toNat = j by omega,
    List.getElem?_eq_getElem lt,show -4-(j : Int) ≤ -4 by omega]

theorem endCell (v : Word) : bits v (cell v.length) = .blank := by
  rw [bits,if_pos (by unfold cell; omega),show (-4-cell v.length).toNat = v.length by
    unfold cell; omega]
  simp

theorem snoc (v : Word) (b : Bool) :
    bits (v ++ [b]) = put (bits v) (cell v.length) (.input b) := by
  funext j
  unfold put
  split
  · subst j
    rw [get _ _ (by simp)]
    simp
  · rename_i h
    unfold bits
    split
    · rename_i le
      by_cases lt : (-4-j).toNat < v.length
      · rw [List.getElem?_append_left lt]
      · unfold cell at h
        rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
    · rfl

variable (x : FormulaInput) (w : Word)
def tape (v : Word) := frame x w (bits v)
def read (v : Word) (i : Int) := (TrackProduct.read 16 SATStamp.size (tape x w v i)).1

theorem before (v : Word) (i : Int) (le : i ≤ -3) : read x w v i = bits v i := by
  simp only [read,tape,frame,board,TrackProduct.tape,TrackProduct.unpack]
  exact SATCanvas.before _ _ _ _ _ _ (by omega)

theorem write (v : Word) (b : Bool) :
    (fun j => if j = cell v.length then
      TrackProduct.pack (.input b : Symbol 16) (output x (cell v.length)) else tape x w v j) =
    tape x w (v ++ [b]) := by
  have eq : bits v = put (bits v) (cell v.length) .blank := by
    funext j; unfold put; split
    · subst j; exact endCell _
    · rfl
  have over := SATCanvas.overwrite (output x) (-2) ((encodeFormula x).length+2) w (bits v)
    (cell v.length) (by unfold cell; omega) .blank (.input b)
  rw [← eq,← snoc] at over
  funext j
  simp only [tape,frame,board,TrackProduct.tape,← over,put]
  split
  · subst j; rfl
  · rfl

end ATL.Complexity.SATTypeBits
