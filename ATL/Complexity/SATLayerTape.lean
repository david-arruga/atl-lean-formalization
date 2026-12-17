import ATL.Complexity.SATLayerWrite

/-! The source marker and the live bank persist across rounds.
The witness workspace has a private continuation marker. -/
namespace ATL.Complexity.SATLayerTape
open DecisionLink SATCanvas Encoding SATBankTape

abbrev D := SATDirectionTape.width
abbrev A := TrackProduct.size 0 space
abbrev width := TrackProduct.size A D
abbrev Sheet := Tape space
abbrev Aux := Tape D

def flip (a b : Nat) : SATAdapterCodec.Code b a (TrackProduct.size a b) where
  put x y := @TrackProduct.pack a b y x
  get z := (TrackProduct.read a b z).swap
  law x y := by rw [TrackProduct.unpack]; rfl

def source (o : Nat) := SATDirectionMark.mark o true
def pair (r : Tape 0) (v : Sheet) (u : Aux) := TrackProduct.tape (TrackProduct.tape r v) u
def wrap (u : Sheet) := SATDirectionTape.tape SATDirectionMark.empty
  (SATDirectionAll.base (SATChildView.clean u))
def board (o : Nat) (v u : Sheet) := pair (source o) v (wrap u)

variable {q : Nat}
def original (M : Machine q space) :=
  SATAdapterCodec.lift (flip A D) (TrackProduct.lift (TrackProduct.plain 0 space) M)
def marker (M : Machine q 0) :=
  SATAdapterCodec.lift (flip A D) (SATAdapterCodec.lift (flip 0 space) M)
def job (M : Machine q D) := TrackProduct.lift (TrackProduct.plain A D) M
def layer (M : Machine q space) := job (SATDirectionTape.main
  (SATMatrixTape.work (SATAdapterCodec.lift (flip space space) M)))

variable {i j : Int} {t : Nat} {b : Bool} (o : Nat)

theorem reversed (a b : Nat) (u : Tape b) (v : Tape a) :
    SATAdapterCodec.joinTape (flip a b) u v = TrackProduct.tape v u := rfl

theorem plain (a b : Nat) (u : Tape a) (v : Tape b) :
    TrackProduct.joinTape (TrackProduct.plain a b) u v = TrackProduct.tape u v := rfl

theorem live {M : Machine q space} {v z : Sheet} (u : Sheet) (h : Call M i v t b j z) :
    Call (original M) i (board o v u) t b j (board o z u) := by
  have w := SATAdapterCodec.call (flip A D) (wrap u) (TrackProduct.call (TrackProduct.plain 0 space) (source o) h)
  simp only [reversed,plain] at w
  exact w

theorem pin {M : Machine q 0} {r s : Tape 0} (v : Sheet) (u : Aux) (h : Call M i r t b j s) :
    Call (marker M) i (pair r v u) t b j (pair s v u) :=
  SATAdapterCodec.call (flip A D) u (SATAdapterCodec.call (flip 0 space) v h)

theorem active {M : Machine q D} {u z : Aux} (v : Sheet) (h : Call M i u t b j z) :
    Call (job M) i (pair (source o) v u) t b j (pair (source o) v z) :=
  TrackProduct.call (TrackProduct.plain A D) (TrackProduct.tape (source o) v) h

theorem working {M : Machine q space} {u z : Sheet} (v : Sheet) (h : Call M i u t b j z) :
    Call (layer M) i (board o v u) t b j (board o v z) :=
  active o v (SATDirectionTape.right _ (SATMatrixTape.working _
    (SATAdapterCodec.call (flip space space) (fun _ => .blank) h)))

end ATL.Complexity.SATLayerTape
