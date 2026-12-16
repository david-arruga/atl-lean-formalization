import ATL.Complexity.MenuVolume

/-! Compare the first halts, charging only the change in preparation.
The formula and projection programs take the same number of ticks. -/
namespace ATL.Complexity.MenuClock
open Encoding EndpointDirectory SharedTable WordPath IndexMemory MenuPipeline
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (t : MenuBanks.Table) (u : IndexKernel.Input)
variable (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "Bound" => NextScheduler.bound K Q M f.decode.nodeCount
local notation "A" => machine Y
local notation "Old" => EvalPipeline.machine IndexedPath.indexed Y
local notation "Start" => State.preparing (k := K) (q := Q) (MenuController.State.load 0 0 t)

def First {α : Type} (a : Machine α) (s : α) (n : Nat) :=
  a.halt (iterate a.tick n s) = true ∧
  ∀ j, j < n → a.halt (iterate a.tick j s) = false

theorem of_path {α : Type} {a : Machine α} {s z : α} {B n : Nat}
    (p : Path a B s n z) (h : a.halt z = true) : First a s n :=
  ⟨by rw [result p]; exact h,first p⟩

def extra {k q p : Nat} (d : Dense k q p) := q*(3*k+4)+3*MenuVolume.active d

theorem difference :
    ∃ n, First Old (.preparing DenseTrace.start) n ∧ First A Start (n+extra (dense x)) := by
  obtain ⟨r,_,_,_,_,h,g,_⟩ := MenuComparison.coupled x t u ids bits out f
  refine ⟨_,of_path g rfl,?_⟩
  have e : Q*(K+2)+1+r+extra (dense x) = MenuSetup.time (dense x)+r := by
    rw [MenuVolume.exactTime,extra]
    simp only [Nat.mul_add,Nat.mul_left_comm (Q) 3,Nat.mul_left_comm (Q) 4]
    omega
  rw [e]
  exact of_path h rfl

def budget (k q m n : Nat) := 4*(q*k)+8*q+3*m+8+(396*m+62)*n

theorem interval :
    ∃ n, Q*(4*K+6)+1 ≤ n ∧ n ≤ budget K Q M N ∧ First A Start n := by
  obtain ⟨r,l,_,_,_,h,_⟩ := MenuComparison.coupled x t u ids bits out f
  have b := MenuVolume.bound x
  refine ⟨_,?_,?_,of_path h rfl⟩
  · rw [MenuVolume.exactTime]; omega
  · unfold IndexedRoot.fuel at l
    rw [MenuVolume.exactTime,budget,Nat.mul_add Q,Nat.mul_left_comm Q 4]
    omega

theorem upper :
    budget K Q M N ≤ 4*(Q*K)+477*M*N ∧ 4*(Q*K)+477*M*N ≤ (4*K+477)*M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have l := Nat.le_mul_of_pos_right M h
  have r := Nat.le_mul_of_pos_left (N) low
  have k := Nat.mul_le_mul_right (K) (Nat.le_trans sm l)
  rw [Nat.mul_comm (M*N) K,← Nat.mul_assoc] at k
  unfold budget
  rw [Nat.add_mul,Nat.add_mul (4*K),Nat.add_mul, Nat.mul_assoc 396,Nat.mul_assoc 477,
    Nat.mul_assoc 4 K M,Nat.mul_assoc 4 (K*M)]
  omega

end ATL.Complexity.MenuClock
