import ATL.Complexity.SATMatrixNext

/-! Move between the scratch-free row interface and the outer sweep
using symbol permutations. Noncanonical symbols remain fixed. -/
namespace ATL.Complexity.SATMatrixLayout
open DecisionLink SATMatrixTape SATPairLayout

variable {n : Nat} (f : Symbol n → Symbol n)

def mapLeft (z : Symbol (TrackProduct.size n n)) :=
  let v := TrackProduct.plain n n
  let p := v.get z
  if v.put p.1 p.2 = z then v.put (f p.1) p.2 else z

theorem packed (a b : Symbol n) :
    mapLeft f (TrackProduct.pack a b) = TrackProduct.pack (f a) b := by
  simp [mapLeft,TrackProduct.plain,TrackProduct.unpack]

theorem involution (h : ∀ z, f (f z) = z) (z : Symbol (TrackProduct.size n n)) :
    mapLeft f (mapLeft f z) = z := by
  let v := TrackProduct.plain n n
  by_cases e : v.put (v.get z).1 (v.get z).2 = z
  · generalize v.get z = p at e
    rw [← e]
    change mapLeft f (mapLeft f (TrackProduct.pack p.1 p.2)) = TrackProduct.pack p.1 p.2
    rw [packed,packed,h]
  · have eq : mapLeft f z = z := if_neg e
    rw [eq,eq]

def encode (z : Symbol SATMatrixTape.width) :=
  let p := TrackProduct.read D D z
  if TrackProduct.pack p.1 p.2 = z then whole.put p.1 p.2 else z

theorem pack (a b : Symbol D) : encode (TrackProduct.pack a b) = whole.put a b := by
  simp [encode,TrackProduct.unpack]

theorem inverse (z : Symbol SATMatrixTape.width) : encode (encode z) = z := by
  generalize e : TrackProduct.read D D z = p
  by_cases h : TrackProduct.pack p.1 p.2 = z
  · rw [← h,pack]
    simp only [whole,TrackProduct.overlay,pack,TrackProduct.twice]
  · have eq : encode z = z := by simp [encode,e,h]
    rw [eq,eq]

def zero : Saved := fun _ => .blank
def rotate := mapLeft (mapLeft transpose)

theorem twice (z) : rotate (rotate z) = z :=
  involution _ (involution _ SATPairLayout.twice) z

theorem permute (s : SATMatrixTape.Row) :
    image rotate (SATMatrixTape.clean s) = SATMatrixTape.clean (image transpose s) := by
  funext j
  simp only [image,rotate,SATMatrixTape.clean,pad,save,TrackProduct.joinTape,half,
    TrackProduct.plain,TrackProduct.tape,packed]

theorem convert (s : SATMatrixTape.Row) :
    image encode (SATMatrixTape.clean s) = board zero s := by
  funext j
  exact pack _ _

theorem row (s : Tape SATCanvas.space) :
    image encode (image rotate (SATMatrixTape.clean (SATChildView.clean s))) =
      board zero (outer s) := by
  rw [permute,orient,convert]

end ATL.Complexity.SATMatrixLayout
