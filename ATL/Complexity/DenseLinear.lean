import ATL.Complexity.DenseBound

/-! The constant may depend on the signature bounds, never on a
particular transition table, its state count or a particular formula. -/
namespace ATL.Complexity.DenseLinear
open Encoding WordPath SharedTable ATLBound
open PrefixImage (Image)
open IndexMemory (Bank)
open PrefixBuildTrace (strategic)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (t : MenuBanks.Table) (old : Image) (u : IndexKernel.Input)
  (scratch ids bits out : Bank)
local notation "D" => TreeDriver.Data.mk (dense x) u ids bits out
local notation "B" => LabelSchedule.limit K Q P M f.decode.nodeCount
local notation "T" => strategic (Instructions.code f)
open DenseBound

theorem absorb (k p : Nat) (hk : K ≤ k) (hp : P ≤ p) :
    budget K Q P M N (T) ≤ 500*(1+k+p+k)*M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have hq := Nat.le_trans sm (Nat.le_mul_of_pos_right M h)
  have ht : T ≤ N := by
    rw [← Instructions.code_length]
    exact List.length_filterMap_le _ _
  have hn := Nat.le_trans ht (Nat.le_mul_of_pos_left (N) low)
  have a := Nat.mul_le_mul hq hk
  have b := Nat.mul_le_mul hq hp
  have c := Nat.mul_le_mul hk hn
  rw [Nat.mul_comm _ k] at a
  rw [Nat.mul_comm _ p] at b
  apply Nat.le_trans (setup x f)
  rw [Nat.mul_assoc (500*(1+k+p+k)),Nat.mul_assoc 500,Nat.add_mul,Nat.add_mul,Nat.add_mul,
    Nat.one_mul]
  exact Nat.mul_le_mul_left 500 (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left a _) b) c)

theorem linear (k p : Nat) :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val),
      y.players.val ≤ k → y.atoms.val ≤ p →
      ∀ (table : MenuBanks.Table) (image : Image) (a : IndexKernel.Input) (z i j o : Bank),
        Query y g table image a z i j o (C*y.game.transitionCount*g.decode.nodeCount) := by
  refine ⟨500*(1+k+p+k),by omega,?_⟩
  intro y g hk hp table image a z i j o
  exact extend y g (solve y g table image a z i j o) (absorb y g k p hk hp)

theorem uniform :
    ∃ C : Nat, 0 < C ∧ ∀ (y : GameInput) (g : InputFormula y.players.val y.atoms.val)
      (table : MenuBanks.Table) (image : Image) (a : IndexKernel.Input) (z i j o : Bank),
      Query y g table image a z i j o
        (C*(y.game.transitionCount*g.decode.nodeCount + y.states.val*y.players.val +
          y.states.val*y.atoms.val + y.players.val*strategic (Instructions.code g))) :=
  ⟨500,by decide,fun y g table image a z i j o =>
    extend y g (solve y g table image a z i j o) (setup y g)⟩

end ATL.Complexity.DenseLinear
