import ATL.Complexity.SATLayerClock

/-! The ordinary row and the general next test both run on the
witness alphabet. Each leaves the auxiliary track blank. -/
namespace ATL.Complexity.SATFullView
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting

def lift {q : Nat} (M : Machine q space) :=
  SATAdapterCodec.lift (SATLayerTape.flip space SATLayerTape.width) M

theorem call {q : Nat} {M : Machine q space} {a b : Tape space}
    {i j : Int} {t : Nat} {y : Bool} (h : Call M i a t y j b) :
    Call (lift M) i (clean a) t y j (clean b) := by
  have p := SATAdapterCodec.call (SATLayerTape.flip space SATLayerTape.width)
    (fun _ => .blank) h
  rw [SATLayerTape.reversed,SATLayerTape.reversed] at p
  exact p

def seed (z : Symbol space) : Symbol SATMatrixTape.width :=
  SATMatrixTape.clean (SATChildView.clean (fun _ => z)) 0

def code : SATAdapterCodec.Code space SATMatrixTape.width W where
  put a m := TrackProduct.pack a (SATAdapterCodec.expand SATLayerTape.width
    (TrackProduct.swap (seed a) m))
  get z :=
    let p := TrackProduct.read space SATLayerTape.width z
    (p.1,TrackProduct.swap (seed p.1) (SATAdapterCodec.expand SATMatrixTape.width p.2))
  law a m := by
    simp only [TrackProduct.unpack,SATAdapterCodec.shrink
      (by decide : SATMatrixTape.width ≤ SATLayerTape.width),TrackProduct.twice]

theorem blank (a : Tape space) :
    SATAdapterCodec.joinTape code a (SATMatrixTape.clean (SATChildView.clean a)) = clean a := by
  have eq : SATMatrixTape.clean (SATChildView.clean a) = fun j => seed (a j) := by
    funext j
    simp only [seed,SATMatrixTape.clean,SATMatrixTape.pad,SATMatrixTape.save,
      SATChildView.clean,TrackProduct.tape,TrackProduct.joinTape]
  rw [eq]
  funext j
  simp only [SATAdapterCodec.joinTape,code,TrackProduct.swap,if_true]
  rfl

def machine := SATAdapterCodec.lift code SATAdapterNext.machine

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]

theorem nextTest (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) :
    ∃ t ≤ SATAdapterNext.cost B, Call machine (-3) s t (SATLiveChecks.next x v i) (-3) s := by
  obtain ⟨_,le,h⟩ := SATAdapterNext.call x pos v p d reach i cur
  have z := SATAdapterCodec.call code (atRow x p v d) h
  rw [blank] at z
  exact ⟨_,le,z⟩

end ATL.Complexity.SATFullView
