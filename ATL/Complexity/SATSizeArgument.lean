import ATL.Complexity.SATSizeLoop

/-! Bracket the unary payload with two separators and remove the
cursor. Erasure preserves the argument on the other track. -/
namespace ATL.Complexity.SATSizeArgument
open Encoding SATSizeLayout SATSizeTrack SATSizeProbe SATSizeLoop SATProfileStrip
open SATProfileRepeat DecisionLink DecisionSeq

def mark (players : Bool) := write players (SATProfileAppend.machine sep)
def machine (players : Bool) := follow (mark players)
  (follow (SATSizeLayout.left SATRegisterCursor.reset) (follow (cycle players)
    (follow (SATSizeLayout.left SATRegisterCursor.remove) (mark players))))
def erase (players : Bool) := write players SATProfileErase.machine
def clock (n : Nat) := (n+1)*price n+6*n+45

variable (x : FormulaInput) (a b : SATCanvas.Ink) (players : Bool) (other : SATSizeTrack.Cell)
local notation "B" => List.length (encodeFormula x)
local notation "N" => count x players
local notation "s" => SATRegisterTape.tape x a b SATPins.empty
local notation "empty" => SATProfileAppend.ready []
local notation "K" => units players N

theorem limit : K ≤ 2*B := by
  have := fits x players
  unfold units; split <;> omega

theorem call :
    ∃ t ≤ clock B, Call (machine players) (-3) (board s (place players other empty)) t
      true (-3) (board s (place players other (arg K 0))) := by
  have cap := fits x players
  have bound := limit x players
  have p := update x a b SATPins.empty players other begin_call
  have u : units players 0 = 0 := by cases players <;> rfl
  have q := source (strip players other 0) (SATRegisterCursor.start x a b)
  rw [strip,u] at q
  obtain ⟨_,ht,r⟩ := SATSizeLoop.run x a b players other N 0 (by omega)
  unfold state at r
  rw [strip,u] at r
  obtain ⟨_,hu,d⟩ := SATRegisterCursor.clear x a b N cap
  have z := source (strip players other N) d
  have last := update x a b SATPins.empty players other (finish K)
  have := Nat.le_trans ht (Nat.mul_le_mul_right _ (by omega : N+1 ≤ B+1))
  exact ⟨_,by unfold clock; omega,pass p (pass q (pass r (pass z last)))⟩

theorem clear :
    ∃ t ≤ 4*B+14, Call (erase players) (-3) (board s (place players other (arg K 0))) t
      true (-3) (board s (place players other empty)) := by
  have := limit x players
  exact ⟨_,by rw [Nat.one_mul]; omega,
    update x a b SATPins.empty players other (SATProfileErase.call K 1 0)⟩

end ATL.Complexity.SATSizeArgument
