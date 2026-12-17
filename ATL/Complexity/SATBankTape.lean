import ATL.Complexity.SATCommitCells

/-! Local edits to the negative cells preserve the compiled table,
the current mask and every other vector cell. -/
namespace ATL.Complexity.SATBankTape
open Encoding SATCanvas SATTypeBits SATSnapshot SATTableCounter DecisionLink TickPath

def digitAt (z : Symbol space) := (TrackProduct.read 16 SATStamp.size z).1
def replace (z : Symbol space) (d : Digit) :=
  TrackProduct.pack d (TrackProduct.read 16 SATStamp.size z).2

variable (x : FormulaInput) (w : Word)

theorem read (a : Ink) (i : Int) (le : i ≤ -3) :
    digitAt (frame x w a i) = a i := by
  simp only [digitAt,frame,board,TrackProduct.tape,TrackProduct.unpack]
  exact SATCanvas.before _ _ _ _ _ _ (by omega)

theorem write (a : Ink) (i : Int) (le : i ≤ -3) (z : Digit) :
    (fun j => if j = i then replace (frame x w a i) z else frame x w a j) =
    frame x w (put a i z) := by
  have eq : put a i (a i) = a := by funext j; simp only [put]; split <;> simp_all
  have over := SATCanvas.overwrite (SATReadRows.output x) (-2) ((encodeFormula x).length+2)
    w a i (by omega) (a i) z
  rw [eq] at over
  funext j
  simp only [replace,frame,board,TrackProduct.tape,TrackProduct.unpack,← over,put]
  split
  · subst j; rfl
  · rfl

theorem edit {n : Nat} {M : Machine n space} {p q : Fin n} {a : Ink}
    {i : Int} {d : Digit} (le : i ≤ -3) (live : M.answer p = none)
    (cmd : M.transition p (frame x w a i) = ⟨q,replace (frame x w a i) d,.right⟩) :
    Path M ⟨p,i,frame x w a⟩ 1 ⟨q,i+1,frame x w (put a i d)⟩ := by
  have e : M.tick ⟨p,i,frame x w a⟩ = ⟨q,i+1,frame x w (put a i d)⟩ := by
    simp only [Machine.tick,live,cmd,Motion.offset,write x w a i le]
  rw [← e]
  exact step live

def atRow (v d : Word) := frame x w (bank v d)

theorem head (v d : Word) :
    digitAt (atRow x w v d (-3)) = .blank := by
  rw [atRow,read _ _ _ _ (by omega),bank,if_neg (by omega)]

theorem prior (v d : Word) (j : Nat) (le : d.length ≤ v.length) (h : j < d.length) :
    marked (digitAt (atRow x w v d (cell j))) = true := by
  rw [atRow,read _ _ _ _ (by unfold cell; omega),processed _ _ _ le h]
  exact (unpack ..).2.2

theorem cursor (v d : Word) (h : d.length < v.length) :
    digitAt (atRow x w v d (cell d.length)) = .input v[d.length] := by
  rw [atRow,read _ _ _ _ (by unfold cell; omega),SATSnapshot.cursor _ _ h]

end ATL.Complexity.SATBankTape
