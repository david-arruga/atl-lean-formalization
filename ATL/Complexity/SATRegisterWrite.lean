import ATL.Complexity.SATRegisterEqual

/-! Materialize a rank as a right pin, or release a supplied pin.
The source is restored even if the answer occupies that same cell. -/
namespace ATL.Complexity.SATRegisterWrite
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterPins SATRankOrder
open DecisionLink DecisionSeq SATRegisterEqual

def transfer := follow (SATSeek.seek .left) (follow (write .left false .stay)
  (follow (write .right true .stay) (SATClear.erase .firstEnd)))
def storeRank := follow setup (follow SATRegisterLoop.cycle
  (follow SATRankReturn.jump (liftPins transfer)))
def release := liftPins (follow (write .firstEnd true .stay)
  (follow (SATClear.erase .right) (SATClear.erase .firstEnd)))

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)
local notation "src" => SATIndex.result x

theorem commit (i r : Nat) (hr : r ≤ B) :
    Call transfer 0 (store (state none i r) src) (0+6+r+1+(1+(1+(r+6+i+1+1))))
      true i (store (target (some r)) src) := by
  have a := SATSeek.find x (state none i r) .left 0 r (Nat.zero_le _) rfl
  have b := change (state none i r) src r .left false .stay (.inr rfl)
  rw [Motion.offset,Int.add_zero,if_neg Bool.false_ne_true,
    show update (state none i r) .left none = origin none i by funext l; cases l <;> rfl] at b
  have c := SATTrial.put x (origin none i) .right r rfl
  rw [show update (origin none i) .right (some r) = origin (some r) i by
    funext l; cases l <;> rfl] at c
  have d := SATClear.remove x (origin (some r) i) .firstEnd r i hr rfl
  rw [show update (origin (some r) i) .firstEnd none = target (some r) by
    funext l; cases l <;> rfl] at d
  exact pass a (pass b (pass c d))

variable (a b : Ink)

theorem write_rank (i : Nat) (lt : i < B) :
    ∃ t ≤ budget B, Call storeRank i (tape x a b empty) t true i (input x a b (rank x i)) := by
  have hi := Nat.le_of_lt lt
  have cap := Nat.le_trans (SATRegisterLoop.fits x i) hi
  obtain ⟨_,ha,start⟩ := begin_call x a b none i lt
  obtain ⟨_,hb,body⟩ := SATRegisterLoop.count x a b none i hi
  have done := lift_call x a b (commit x i _ cap)
  have e : target none = empty := by funext k; cases k <;> rfl
  rw [e] at start
  exact ⟨_,by unfold budget; omega,pass start (pass body (pass (SATRankReturn.advance _) done))⟩

theorem clear (i k : Nat) (hi : i ≤ B) (hk : k ≤ B) :
    ∃ t ≤ 4*B+17, Call release i (input x a b k) t true i (tape x a b empty) := by
  have p := SATTrial.put x (target (some k)) .firstEnd i rfl
  have q := SATClear.remove x (origin (some k) i) .right i k hi rfl
  rw [show update (origin (some k) i) .right none = origin none i by
    funext l; cases l <;> rfl] at q
  have r := SATClear.remove x (origin none i) .firstEnd k i hk rfl
  rw [show update (origin none i) .firstEnd none = empty by funext l; cases l <;> rfl] at r
  exact ⟨_,by omega,lift_call x a b (pass p (pass q r))⟩

end ATL.Complexity.SATRegisterWrite
