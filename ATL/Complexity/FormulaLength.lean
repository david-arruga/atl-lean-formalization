import ATL.Complexity.IndexedWidth

/-! Any length that counts at least one unit per occurrence works.
This includes the payload length of the existing binary syntax, but
does not charge a parser or model the input as a bit tape. -/
namespace ATL.Complexity.FormulaLength
open Encoding IndexedMeter IndexedTime ModelChecking
open IndexMemory (Bank)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount

theorem payload : N ≤ f.payloadBits (indexWidth P) := by
  have := nodes_le_payload f (indexWidth P)
  omega

theorem padded (prices : Prices) (d : ActiveSchedule.Input K Q P)
    (i j o : Bank) (t t' : Nat) (ok : Indexed x f prices d i j o t) (h : t ≤ t') :
    Indexed x f prices d i j o t' := by
  obtain ⟨n,r,a,b⟩ := ok
  exact ⟨n,r,a,Nat.le_trans b h⟩

theorem linear (prices : Prices) :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val)
      (d : ActiveSchedule.Input y.players.val y.states.val y.atoms.val),
      ActiveInput.Represents y g d → ∀ (i j o : Bank) (length : Nat),
      g.decode.nodeCount ≤ length →
      Indexed y g prices d i j o (C*y.game.transitionCount*length) := by
  obtain ⟨c,pos,h⟩ := ModelChecking.linear prices
  exact ⟨c,pos,fun y g d r i j o _ l =>
    padded y g prices d i j o _ _ (h y g d r i j o) (Nat.mul_le_mul_left _ l)⟩

end ATL.Complexity.FormulaLength
