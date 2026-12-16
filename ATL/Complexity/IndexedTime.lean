import ATL.Complexity.IndexedMeter

/-! A charged specification of model checking. The time bound covers
the complete live trace. No output charge is inferred from host time. -/
namespace ATL.Complexity.IndexedTime
open Encoding WordPath ATLBound IndexedCost IndexedMeter
open IndexMemory (Bank)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount

variable {α : Type} (a : Machine α) (initial : α) (B : Nat)
  (run : Nat → Option Bank) (out : Bank) (kind : α → Kind) (prices : Prices)

def Within (time : Nat) :=
  ∃ n, Solves x f a initial B run out n ∧ MenuClock.First a initial n ∧
    cost prices a kind n initial ≤ time

theorem measure {t C : Nat} (pos : 0 < t)
    (h : Solves x f a initial B run out (C*t)) :
    Within x f a initial B run out kind prices (ceiling prices*(C+2)*t) := by
  obtain ⟨n,le,z,w,path,halt,first,region,read⟩ := h
  exact ⟨n,⟨n,Nat.le_refl _,z,w,path,halt,first,region,read⟩,
    first,charged prices a kind n t C initial pos le⟩

theorem product : 0 < M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  exact Nat.mul_pos (by omega) h

theorem result (time : Nat) (ok : Within x f a initial B run out kind prices time) (s : Fin Q) :
    (run time).map (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies f.decode s := by
  obtain ⟨n,h,_,l⟩ := ok
  have i := (sandwich prices a kind n initial).1
  unfold cost at l
  exact answer x f (extend x f h (show n ≤ time by omega)) s

end ATL.Complexity.IndexedTime
