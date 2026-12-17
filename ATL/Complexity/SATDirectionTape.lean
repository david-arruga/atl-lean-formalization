import ATL.Complexity.SATDirectionMark

/-! A passive marker during matrix operations and a passive matrix
during marker operations. Both views use one physical head. -/
namespace ATL.Complexity.SATDirectionTape
open DecisionLink SATDirectionMark SATMatrixTape

abbrev width := TrackProduct.size 0 SATMatrixTape.width
def view : TrackProduct.View SATMatrixTape.width 0 where
  put a b := @TrackProduct.pack 0 SATMatrixTape.width b a
  get z := (TrackProduct.read 0 SATMatrixTape.width z).swap
  law a b := by rw [TrackProduct.unpack]; rfl

def tape (r : Tape 0) (s : Full) := TrackProduct.tape r s
def field {q : Nat} (M : Machine q 0) := TrackProduct.lift view M
def main {q : Nat} (M : Machine q SATMatrixTape.width) :=
  TrackProduct.lift (TrackProduct.plain 0 SATMatrixTape.width) M
def back := main (work SATRankReturn.rewind)
def jump := main (work SATRankReturn.jump)

variable {i j : Int} {t q : Nat} {b : Bool}

theorem left {M : Machine q 0} {u v : Tape 0} (s : Full) (p : Call M i u t b j v) :
    Call (field M) i (tape u s) t b j (tape v s) := TrackProduct.call view s p

theorem right {M : Machine q SATMatrixTape.width} {s z : Full} (r : Tape 0)
    (p : Call M i s t b j z) : Call (main M) i (tape r s) t b j (tape r z) :=
  TrackProduct.call (TrackProduct.plain 0 SATMatrixTape.width) r p

theorem advance (r : Tape 0) (v : Saved) (s : SATMatrixTape.Row) :
    Call jump (-3) (tape r (board v s)) 3 true 0 (tape r (board v s)) :=
  right r (working v (SATRankReturn.advance s))

theorem rewind (r : Tape 0) (v : Saved) (x : Encoding.FormulaInput) (a b : SATCanvas.Ink)
    (l : Nat) (lt : l < (Encoding.encodeFormula x).length) :
    let s := tape r (board v (SATRegisterTape.tape x a b SATPins.empty))
    Call back l s (l+4) true (-3) s := by
  rw [show l+4 = ((l : Int)+3).toNat+1 by omega]
  exact right r (working v (SATChildQueries.parent (SATQueryTape.stack x b SATPins.empty)
    (SATLocalSweep.restore x a l (by omega) (by omega))))

end ATL.Complexity.SATDirectionTape
