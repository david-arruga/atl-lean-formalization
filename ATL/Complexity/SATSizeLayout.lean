import ATL.Complexity.SATSizeTrack

/-! The row pair has its delimiter at −3. The profile workspace
uses zero as its left guard. Every transfer pays for both moves. -/
namespace ATL.Complexity.SATSizeLayout
open DecisionLink DecisionSeq TrackProduct SATProfileBuild SATSizeTrack Encoding SATCanvas

abbrev W := SATChildView.width
abbrev width := SATProfileWorkspace.width W
abbrev Rows := Tape W
def reverseView : View alphabet W where
  put a b := @TrackProduct.pack W alphabet b a
  get z := (TrackProduct.read W alphabet z).swap
  law a b := by rw [unpack]; rfl

def board (s : Rows) (u : Aux) := joinTape (plain W alphabet) s u
def left {q : Nat} (M : Machine q W) := lift reverseView M
def right {q : Nat} (M : Machine q alphabet) := lift (plain W alphabet) M
def enter := left SATRankReturn.jump
def back := left SATRankReturn.rewind
def write {q : Nat} (players : Bool) (M : Machine q 1) :=
  follow enter (follow (right (select players M)) back)

variable {i j : Int} {t : Nat} {y : Bool}
theorem source {q : Nat} {M : Machine q W} {s v : Rows} (u : Aux)
    (h : Call M i s t y j v) :
    Call (left M) i (board s u) t y j (board v u) :=
  TrackProduct.call reverseView u h

theorem jump (s : Rows) (u : Aux) : Call enter (-3) (board s u) 3 true 0 (board s u) :=
  source u (SATRankReturn.advance s)

variable (x : FormulaInput) (a b : Ink) (p : SATPins.Pins)
local notation "s" => SATRegisterTape.tape x a b p

theorem rewind (u : Aux) : Call back 0 (board s u) 4 true (-3) (board s u) := by
  have := SATRegisterAddress.capacity x
  exact source u (SATChildQueries.parent (SATQueryTape.stack x b p)
    (SATLocalSweep.restore x a 0 (by omega) (by omega)))

theorem update {q : Nat} {M : Machine q 1} {v z : SATSizeTrack.Cell} (players : Bool) (other : SATSizeTrack.Cell)
    (h : Call M 0 v t true 0 z) :
    Call (write players M) (-3) (board s (place players other v)) (3+(t+4))
      true (-3) (board s (place players other z)) :=
  pass (jump _ _) (pass (TrackProduct.call (plain W alphabet) s
    (SATSizeTrack.change players other h)) (rewind x a b p _))

end ATL.Complexity.SATSizeLayout
