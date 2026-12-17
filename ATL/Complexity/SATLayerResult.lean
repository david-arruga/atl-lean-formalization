import ATL.Complexity.SATLayerReset

/-! A passive copy of the calling row keeps its original cursor.
Only the final witness bit at that cursor is read. -/
namespace ATL.Complexity.SATLayerResult
open Encoding SATCanvas SATBankTape SATLayerTape DecisionLink

abbrev W := TrackProduct.size space SATLayerTape.width
def sheet (a : Sheet) (s : Tape SATLayerTape.width) := TrackProduct.tape a s
def lift {q : Nat} (M : Machine q SATLayerTape.width) :=
  TrackProduct.lift (TrackProduct.plain space SATLayerTape.width) M

theorem run {q : Nat} {M : Machine q SATLayerTape.width} {i j : Int} {t : Nat}
    {b : Bool} {s z : Tape SATLayerTape.width} (a : Sheet) (p : Call M i s t b j z) :
    Call (lift M) i (sheet a s) t b j (sheet a z) :=
  TrackProduct.call (TrackProduct.plain space SATLayerTape.width) a p

def cursor (z : Symbol W) :=
  SATSnapshot.marked (digitAt (TrackProduct.read space SATLayerTape.width z).1)

def value (z : Symbol W) :=
  let work := (TrackProduct.read space SATLayerTape.width z).2
  let aux := (TrackProduct.read A D work).2
  let matrix := (TrackProduct.read 0 SATMatrixTape.width aux).2
  let padded := (SATMatrixTape.whole.get matrix).1
  let row := (SATMatrixTape.half.get padded).1
  SATSnapshot.old (digitAt (TrackProduct.read space space row).1)

theorem marked (a : Sheet) (s : Tape SATLayerTape.width) (i : Int) :
    cursor (sheet a s i) = SATSnapshot.marked (digitAt (a i)) := by
  simp only [cursor,sheet,TrackProduct.tape,TrackProduct.unpack]

theorem bit (a v u : Sheet) (o : Nat) (i : Int) :
    value (sheet a (SATLayerTape.board o v u) i) = SATSnapshot.old (digitAt (u i)) := by
  simp only [value,sheet,SATLayerTape.board,pair,wrap,SATDirectionTape.tape,
    SATDirectionAll.base,SATMatrixTape.board,SATMatrixTape.pad,SATMatrixTape.save,
    SATChildView.clean,TrackProduct.tape,TrackProduct.joinTape,TrackProduct.unpack,
    SATMatrixTape.whole.law,SATMatrixTape.half.law]

end ATL.Complexity.SATLayerResult
