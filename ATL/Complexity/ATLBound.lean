import ATL.Complexity.ActiveMachine
import ATL.Complexity.LabelBootAnswer

/-! A product bound with one constant outside the input quantifiers.
The algorithm must exhibit a legal path, halt for the first time and
return the entire semantic region in the actual executable interface. -/
namespace ATL.Complexity.ATLBound
open Encoding WordPath
open IndexMemory (Bank)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount

def Region (w out : Bank) : Prop :=
  (∀ s : Fin Q, w s.val ≤ 1 ∧
    (w s.val = 1 ↔ x.game.toModel.Satisfies f.decode s)) ∧
  ∀ j, Q ≤ j → w j = out j

theorem region {w out : Bank}
    (l : ∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat)
    (tail : ∀ j, Q ≤ j → w j = out j) : Region x f w out := by
  refine ⟨?_,tail⟩
  intro s
  rw [l s,← RegionEval.semantic x f s]
  change _ ∧ (_ ↔ (RegionEval.eval x f).bits[s.val] = true)
  cases (RegionEval.eval x f).bits[s.val] <;> decide

def Solves {α : Type} (a : Machine α) (initial : α) (B : Nat)
    (run : Nat → Option Bank) (out : Bank) (time : Nat) : Prop :=
  ∃ n ≤ time, ∃ z w,
    Path a B initial n z ∧ a.halt z = true ∧ MenuClock.First a initial n ∧
    Region x f w out ∧ ∀ fuel ≥ n, run fuel = some w ∧ MenuMeter.ticks a fuel initial = n

variable {α : Type} {a : Machine α} {initial z : α} {B n time : Nat}
  {run : Nat → Option Bank} {out w : Bank}

theorem certify (p : Path a B initial n z) (halt : a.halt z = true)
    (le : n ≤ time) (ok : Region x f w out)
    (read : ∀ fuel ≥ n, run fuel = some w) : Solves x f a initial B run out time :=
  ⟨n,le,z,w,p,halt,MenuClock.of_path p halt,ok,
    fun fuel room => ⟨read fuel room,MenuMeter.measure a p halt room⟩⟩

theorem extend (h : Solves x f a initial B run out n) (le : n ≤ time) :
    Solves x f a initial B run out time := by
  obtain ⟨j,l,r⟩ := h
  exact ⟨j,Nat.le_trans l le,r⟩

theorem answer (h : Solves x f a initial B run out time) (s : Fin Q) :
    (run time).map (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies f.decode s := by
  obtain ⟨n,l,_,w,_,_,_,ok,r⟩ := h
  rw [(r time l).1,Option.map_some,Option.some.injEq]
  exact (ok.1 s).2

end ATL.Complexity.ATLBound
