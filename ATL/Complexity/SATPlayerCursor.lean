import ATL.Complexity.SATPlayerBoundary

/-! Initialize and advance the player index while preserving the
descriptor address. A one-past target is available for the last test. -/
namespace ATL.Complexity.SATPlayerCursor
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterPins SATRegisterEqual
open DecisionLink DecisionSeq SATLocalRead

def start := follow (liftPins (write .firstEnd true .stay))
  (follow SATRankReturn.rewind (follow SATRankReturn.jump
    (follow (liftPins (write .right true .stay)) (liftPins (SATClear.erase .firstEnd)))))
def step := liftPins (follow (write .firstEnd true .stay)
  (follow SATRegisterCursor.move (SATClear.erase .firstEnd)))

variable (x : FormulaInput) (a b : Ink) (i : Nat)
local notation "B" => List.length (encodeFormula x)

theorem begin_call (lt : i < B) :
    ∃ t ≤ 2*B+17, Call start i (SATRegisterTape.tape x a b empty) t true i (input x a b 0) := by
  have p := SATRankReturn.pin x a b i
  have q := SATChildQueries.parent (SATQueryTape.stack x b (anchor i))
    (SATLocalSweep.restore x a i (by omega) (by omega))
  have r := SATTrial.put x (anchor i) .right 0 rfl
  rw [show update (anchor i) .right (some 0) = origin (some 0) i by funext l; cases l <;> rfl] at r
  have u := SATClear.remove x (origin (some 0) i) .firstEnd 0 i (Nat.zero_le _) rfl
  rw [show update (origin (some 0) i) .firstEnd none = target (some 0) by
    funext l; cases l <;> rfl] at u
  exact ⟨_,by omega,pass p (pass q (pass (SATRankReturn.advance _)
    (pass (lift_call x a b r) (lift_call x a b u))))⟩

theorem next (k : Nat) (lt : i < B) (hk : k < B) :
    ∃ t ≤ 4*B+19, Call step i (input x a b k) t true i (input x a b (k+1)) := by
  have p := SATTrial.put x (target (some k)) .firstEnd i rfl
  have q := SATSeek.find x (origin (some k) i) .right i k (by omega) rfl
  have r := change (origin (some k) i) (SATIndex.result x) k .right false .right (.inr rfl)
  rw [Motion.offset,← Int.natCast_succ,if_neg Bool.false_ne_true,
    show update (origin (some k) i) .right none = anchor i by funext l; cases l <;> rfl] at r
  have u := SATTrial.put x (anchor i) .right (k+1) rfl
  rw [show update (anchor i) .right (some (k+1)) = origin (some (k+1)) i by
    funext l; cases l <;> rfl] at u
  have z := SATClear.remove x (origin (some (k+1)) i) .firstEnd (k+1) i hk rfl
  rw [show update (origin (some (k+1)) i) .firstEnd none = target (some (k+1)) by
    funext l; cases l <;> rfl] at z
  exact ⟨_,by omega,lift_call x a b (pass p (pass (pass q (pass r u)) z))⟩

end ATL.Complexity.SATPlayerCursor
