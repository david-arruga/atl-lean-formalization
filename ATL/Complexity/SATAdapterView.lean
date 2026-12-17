import ATL.Complexity.SATAdapterCodec

/-! Reuse the matrix child scan. A spare component distinguishes
canonical pairs from all remaining symbols, including scratch writes. -/
namespace ATL.Complexity.SATAdapterView
open SATMatrixTape SATAdapterCodec DecisionLink

variable {a b : Nat} (v : TrackProduct.View W b) (data : Code a b D)
  (extra : Code a (TrackProduct.size W b) D)

def encode (x : Symbol a) (z : Symbol (TrackProduct.size W b)) :=
  let p := v.get z
  if v.put p.1 p.2 = z then whole.put (half.put p.1 .blank) (data.put x p.2)
  else whole.put (half.put .blank (.input true)) (extra.put x z)

def decode (z : Symbol SATMatrixTape.width) :=
  let p := whole.get z
  let q := half.get p.1
  if q.2 = .blank then
    let r := data.get p.2
    (r.1,v.put q.1 r.2)
  else extra.get p.2

theorem packed (x : Symbol a) (s : Symbol W) (u : Symbol b) :
    encode v data extra x (v.put s u) = whole.put (half.put s .blank) (data.put x u) := by
  simp only [encode,v.law,if_true]

def codec : Code a (TrackProduct.size W b) SATMatrixTape.width where
  put := encode v data extra
  get := decode v data extra
  law x z := by
    by_cases h : v.put (v.get z).1 (v.get z).2 = z
    · generalize v.get z = p at h
      rw [← h,packed]
      simp only [decode,whole.law,half.law,data.law,if_true]
    · simp only [encode,if_neg h,decode,whole.law,half.law,extra.law,reduceCtorEq,if_false]

theorem board (s : Tape W) (u : Tape b) (x : Tape a) :
    SATAdapterCodec.joinTape (codec v data extra) x (TrackProduct.joinTape v s u) =
      SATMatrixTape.board (SATAdapterCodec.joinTape data x u) s := by
  funext i
  exact packed v data extra (x i) (s i) (u i)

end ATL.Complexity.SATAdapterView
