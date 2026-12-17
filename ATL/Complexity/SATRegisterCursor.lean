import ATL.Complexity.SATRegisterAddress

/-! Manage a target pin at the common delimiter, and distinguish
exhaustion from a failed visit by reading the current cell. -/
namespace ATL.Complexity.SATRegisterCursor
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterPins SATRegisterEqual
open DecisionLink DecisionSeq SATLocalRead SATChildView

def reset := follow SATRankReturn.jump (follow (liftPins (write .right true .stay))
  SATRankReturn.rewind)
def move := follow (SATSeek.seek .right)
  (follow (write .right false .right) (write .right true .stay))
def bump := follow (liftPins move) SATRankReturn.rewind
def remove := follow SATRankReturn.jump (follow (liftPins (SATClear.erase .right))
  SATRankReturn.rewind)

def delimiter : Machine 3 space where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z :=
    let cell := (TrackProduct.read 16 SATStamp.size z).2
    ⟨if SATSpan.data cell == .blank then 1 else 2,z,.stay⟩

def close := BooleanLink.machine (fun y _ => y)
  (TrackProduct.lift SATChildQueries.reverseView delimiter)
  (follow SATRankReturn.rewind remove)

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)
local notation "baseTape" => SATRegisterTape.tape x a b empty
local notation "T" => input x a b

theorem start : Call reset (-3) baseTape 8 true (-3) (T 0) := by
  have pos := SATRegisterAddress.capacity x
  have p := lift_call x a b (SATTrial.put x empty .right 0 rfl)
  have q := SATChildQueries.parent (SATQueryTape.stack x b (target (some 0)))
    (SATLocalSweep.restore x a 0 (by omega) (by omega))
  exact pass (SATRankReturn.advance _) (pass p q)

theorem increment (i k : Nat) (hi : i < B) (hk : k+1 < B) :
    ∃ t ≤ 3*B+15, Call bump i (T k) t true (-3) (T (k+1)) := by
  have p := SATSeek.find x (target (some k)) .right i k (by omega) rfl
  have q := change (target (some k)) (SATIndex.result x) k .right false .right (.inr rfl)
  rw [Motion.offset,← Int.natCast_succ,if_neg Bool.false_ne_true,
    show update (target (some k)) .right none = empty by funext l; cases l <;> rfl] at q
  have r := SATTrial.put x empty .right (k+1) rfl
  have back := SATChildQueries.parent (SATQueryTape.stack x b (target (some (k+1))))
    (SATLocalSweep.restore x a (k+1 : Nat) (by omega) (by omega))
  exact ⟨_,by omega,pass (lift_call x a b (pass p (pass q r))) back⟩

theorem clear (k : Nat) (hk : k < B) :
    ∃ t ≤ 2*B+15, Call remove (-3) (T k) t true (-3) baseTape := by
  have p := SATClear.remove x (target (some k)) .right 0 k (Nat.zero_le _) rfl
  rw [show update (target (some k)) .right none = empty by funext l; cases l <;> rfl] at p
  have back := SATChildQueries.parent (home x b) (SATLocalSweep.restore x a k (by omega) (by omega))
  exact ⟨_,by omega,pass (SATRankReturn.advance _) (pass (lift_call x a b p) back)⟩

theorem probe (l : Int) (lo : -3 ≤ l) (hi : l < B) :
    Call delimiter l (home x a) 1 (decide (l = -3)) l (home x a) := by
  have h : (SATSpan.data (SATReadRows.output x l) == .blank) = decide (l = -3) := by
    by_cases e : l = -3
    · simp [e,SATSpan.left]
    · have n := (SATSpan.span x).2 l (by omega) (by omega)
      simp [n,e]
  rw [home,SATQueryTape.clean]
  have p := InputCursor.unchanged (M := delimiter) (i := l) (p := 0)
    (q := if l = -3 then 1 else 2) (m := .stay) (s := board (SATReadRows.output x) a)
    rfl rfl (by simp only [delimiter,board,TrackProduct.tape,TrackProduct.unpack,h,decide_eq_true_eq])
  rw [Motion.offset,Int.add_zero] at p
  exact ⟨_,p,by by_cases e : l = -3 <;> simp [e,delimiter]⟩

theorem finish (l : Int) (lo : -3 ≤ l) (hi : l < B) (k : Nat) (hk : k < B) :
    ∃ t ≤ 3*B+20, Call close l (T k) t (decide (l = -3)) (-3) baseTape := by
  let r := SATQueryTape.stack x b (target (some k))
  obtain ⟨_,le,p⟩ := clear x a b k hk
  have q := SATChildQueries.parent r (SATLocalSweep.restore x a l lo hi)
  exact ⟨_,by omega,BooleanLink.call (fun y _ => y)
    (SATChildQueries.parent r (probe x a l lo hi)) (pass q p)⟩

end ATL.Complexity.SATRegisterCursor
