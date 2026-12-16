import ATL.Complexity.IndexedTime

/-! Indexed ATL model checking in time O(mℓ), where m counts joint
profiles with multiplicity and ℓ counts constructor occurrences.
The machine and its output routine are fixed by the specification.
Prices for word operations and handle control are input independent. -/
namespace ATL.Complexity.ModelChecking
open Encoding IndexedMeter IndexedTime
open IndexMemory (Bank)
open ActiveSchedule (Input)
open ActiveMachine
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount

def Indexed (prices : Prices) (d : Input K Q P) (i j o : Bank) (time : Nat) :=
  Within x f (machine d o) (start i j)
    (LabelSchedule.limit K Q P d.directory.volume d.code.size)
    (run d o i j) o IndexedCost.indexed prices time

/-- One constant works for arbitrary player and proposition counts.
The representation hypothesis specifies input layout only. -/
theorem linear (prices : Prices) :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val)
      (d : Input y.players.val y.states.val y.atoms.val),
      ActiveInput.Represents y g d → ∀ i j o : Bank,
      Indexed y g prices d i j o (C*y.game.transitionCount*g.decode.nodeCount) := by
  refine ⟨ceiling prices*(477+2),by unfold ceiling; omega,?_⟩
  intro y g d h i j o
  have ok := ActiveBound.solve y g d.directory d.labels d.code d.endpoints i j o
    (ActiveInput.cache h) h.formula h.labels
  unfold ActiveBound.Query at ok
  rw [← h.successors,Nat.mul_assoc 477] at ok
  unfold Indexed
  rw [h.volume,Nat.mul_assoc]
  exact measure _ _ _ _ _ _ _ _ _ (product y g) ok

theorem satisfies (prices : Prices) (d : Input K Q P) (i j o : Bank) (time : Nat)
    (h : Indexed x f prices d i j o time) (s : Fin Q) :
    (run d o i j time).map (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies f.decode s :=
  IndexedTime.result _ _ _ _ _ _ _ _ _ time h s

/-- The witness can be run directly on the indexed input headers. -/
theorem executable (d : Input K Q P) (h : ActiveInput.Represents x f d)
    (i j o : Bank) (s : Fin Q) :
    (ActiveAnswer.evaluate d i j o).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  have a := ActiveAnswer.correct x f d.directory d.labels d.code d.endpoints i j o
    (ActiveInput.cache h) h.formula h.labels s
  rw [← h.successors] at a
  exact a

end ATL.Complexity.ModelChecking
