import ATL.Complexity.IndexedAnswer

/-! The preparation pass is compulsory even for an atomic formula.
Isolate its dependence on the number of players before fixing a signature. -/
namespace ATL.Complexity.IndexedBounds
open Encoding SharedTable WordPath EvalPipeline IndexedPath
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
variable (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank)
  (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
local notation "A" => machine indexed Y

theorem upper :
    budget K Q M N ≤ Q*K+473*M*N ∧ Q*K+473*M*N ≤ (K+473)*M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have l := Nat.le_mul_of_pos_right M h
  have r := Nat.le_mul_of_pos_left (N) low
  have k := Nat.mul_le_mul_right (K) (Nat.le_trans sm l)
  rw [Nat.mul_comm (M*N) K,← Nat.mul_assoc] at k
  unfold budget
  rw [Nat.add_mul,Nat.add_mul K,Nat.add_mul, Nat.mul_assoc 396,Nat.mul_assoc 473]
  omega

theorem interval :
    ∃ n, Q*(K+2)+1 ≤ n ∧ n ≤ Q*K+473*M*N ∧
      (A).halt (iterate (A).tick n (.preparing DenseTrace.start)) = true ∧
      ∀ j, j < n → (A).halt (iterate (A).tick j (.preparing DenseTrace.start)) = false := by
  obtain ⟨n,k,h,g⟩ := IndexedAnswer.first x u ids bits out f
  refine ⟨n,?_,Nat.le_trans k (upper x f).1,h,g⟩
  have sm := DenseArena.states x.game
  have p := PathEmbedding.liftPath (setup indexed Y (b := M+K) (B := M+K)
    (Nat.le_refl _) (by omega)) (DenseSetup.path x)
  apply Nat.le_of_not_lt
  intro e
  have l := first p n (by omega)
  rw [h] at l
  contradiction

theorem fixed (i : Fin Q) :
    (IndexedAnswer.run Y ((K+473)*M*N)).map (fun w => w i.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode i :=
  IndexedAnswer.semantic x u ids bits out f _ (Nat.le_trans (upper x f).1 (upper x f).2) i

end ATL.Complexity.IndexedBounds
