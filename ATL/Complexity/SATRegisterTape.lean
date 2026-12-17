import ATL.Complexity.SATRegisterPins

/-! The parent supplies the marked word. Only the child's spare pins
change during counting. -/
namespace ATL.Complexity.SATRegisterTape
open Encoding SATCanvas SATChildView SATQueryTape SATLocalRead SATPins SATTracks
open SATRegisterPins DecisionLink DecisionSeq

def liftPins {n : Nat} (M : Machine n alphabet) :=
  TrackProduct.lift view (lift (keep M))

def setup := follow (liftPins (write .firstEnd true .stay))
  (follow SATRankReturn.rewind (follow SATRankReturn.jump
    (follow (liftPins (write .left true .stay)) (liftPins (SATSeek.seek .firstEnd)))))
def exitTest := follow SATRankReturn.jump (liftPins finish)
def previous := TrackProduct.lift SATChildQueries.reverseView SATRankPrevious.machine
def advance := liftPins increment

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)

def tape (p : Pins) := pairTape (home x a) (stack x b p)

theorem lift_call {n : Nat} {M : Machine n alphabet} {p q : Pins} {l j : Int} {t : Nat}
    {y : Bool} (h : Call M l (store p (SATIndex.result x)) t y j (store q (SATIndex.result x))) :
    Call (liftPins M) l (tape x a b p) t y j (tape x a b q) :=
  TrackProduct.call view _ (SATQueryTape.call x b (keeping empty h))

variable (k : Option Nat) (i : Nat)
local notation "T" => tape x a b

theorem begin_call (hi : i < B) :
    ∃ t ≤ 2*B+16, Call setup i (T (target k)) t true i (T (state k i 0)) := by
  have save := lift_call x a b (SATTrial.put x (target k) .firstEnd i rfl)
  have back := SATChildQueries.parent (stack x b (origin k i))
    (SATLocalSweep.restore x a i (by omega) (by omega))
  have start := lift_call x a b (SATTrial.put x (origin k i) .left 0 rfl)
  have ret := lift_call x a b (SATSeek.find x (state k i 0) .firstEnd 0 i (Nat.zero_le _) rfl)
  exact ⟨_,by omega,pass save (pass back (pass (SATRankReturn.advance _) (pass start ret)))⟩

theorem next (r j : Nat) (hj : j ≤ B) (hr : r < B) :
    ∃ t ≤ 4*B+19, Call advance j (T (state k i r)) t true j (T (state k i (r+1))) :=
  ⟨_,by omega,lift_call x a b (SATRegisterPins.step x k i r j hj hr)⟩

theorem cleanup (hi : i ≤ B) (r : Nat) (hr : r ≤ B) :
    ∃ t ≤ 3*B+20, Call exitTest (-3) (T (state k i r)) t (decide (k = some r)) i (T (target k)) :=
  ⟨_,by omega,pass (SATRankReturn.advance _) (lift_call x a b (close x k i r hr))⟩

end ATL.Complexity.SATRegisterTape
