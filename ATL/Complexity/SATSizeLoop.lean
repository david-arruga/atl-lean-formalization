import ATL.Complexity.SATSizeLayout

/-! Synchronize a rank cursor and an append-only size argument.
There is one final negative probe even for a zero count. -/
namespace ATL.Complexity.SATSizeLoop
open Encoding SATSizeLayout SATSizeTrack SATSizeProbe SATRegisterCursor
open DecisionLink DecisionSeq DecisionCycle

def push (players : Bool) := follow (write players (add players).2)
  (SATSizeLayout.left SATMatrixCursor.inc)
def cycle (players : Bool) := loop (stop SATSizeLayout.width true)
  (follow (SATSizeLayout.left (probe players).2) (push players))
def price (n : Nat) := cost n+11*n+39

variable (x : FormulaInput) (a b : SATCanvas.Ink) (players : Bool) (other : SATSizeTrack.Cell)
local notation "B" => List.length (encodeFormula x)
local notation "N" => count x players
local notation "T" => SATRegisterEqual.input x a b

def strip (k : Nat) := place players other (SATProfileAppend.ready (segment (units players k)))
def state (k : Nat) := board (T k) (strip players other k)
local notation "S" => state x a b players other

theorem advance (k : Nat) (lt : k < N) :
    ∃ t ≤ 11*B+37, Call (push players) (-3) (S k) t true (-3) (S (k+1)) := by
  have cap := fits x players
  obtain ⟨_,ht,p⟩ := SATSizeTrack.step players k
  have q := update x a b (SATRegisterPins.target (some k)) players other p
  obtain ⟨_,hu,r⟩ := SATRegisterCursor.increment x a b 0 k (by omega) (by omega)
  have z := source (strip players other (k+1)) (pass (SATRankReturn.advance _) r)
  exact ⟨_,by omega,pass q z⟩

theorem run (n k : Nat) (eq : k+n = N) :
    ∃ t ≤ (n+1)*price B, Call (cycle players) (-3) (S k) t true (-3) (S N) := by
  induction n generalizing k with
  | zero | succ n ih =>
    obtain ⟨_,ht,p⟩ := SATSizeProbe.call x a b players k (by omega)
    have q := source (strip players other k) p
    first
    | rw [show k = N by omega,decide_eq_false (Nat.lt_irrefl _)] at q
      rw [show k = N by omega]
      exact ⟨_,by unfold price; omega,done (stopped _ _ true) (fail (push players) q)⟩
    | have lt : k < N := by omega
      rw [decide_eq_true lt] at q
      obtain ⟨_,hu,r⟩ := advance x a b players other k lt
      obtain ⟨_,hv,z⟩ := ih (k+1) (by omega)
      rw [Nat.succ_mul (n+1)]
      exact ⟨_,by unfold price at hv ⊢; omega,again (stopped _ _ true) (pass q r) z⟩

end ATL.Complexity.SATSizeLoop
