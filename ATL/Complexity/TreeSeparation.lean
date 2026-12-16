import ATL.Complexity.TreeAnswer

/-! Even with a valid game cache, copying one explicit mask can
exceed any signature-independent multiple of profiles times nodes. -/
namespace ATL.Complexity.TreeSeparation
open Encoding SharedTable WordPath PathEmbedding IndexMemory TreeDriver
open PrefixImage (Image)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (e : Entry) (u : IndexKernel.Input) (ids bits out : Bank)
  (f : InputFormula x.players.val x.atoms.val) (old : Image)
local notation "N" => f.decode.nodeCount
local notation "D" => Data.mk (dense x) u ids bits out
local notation "B" => FetchMachine.limit K Q P M f.decode.nodeCount
local notation "C" => PrefixBuildTrace.cost (Instructions.code f)
open PrefixBuildTrace MenuForced

theorem timeout (j : Nat) (lt : j < C) :
    run D e old f j = none := by
  have p := liftPath (compiler D e (Nat.le_refl _)) (TreeCompile.path old f)
  have h := MenuSeparation.early p lt
  unfold run
  split
  · rename_i eq
    rw [eq] at h
    contradiction
  · rfl

theorem noneInChain (k n : Nat) : strategic (Instructions.code (chain k n)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem exceeds (a q n : Nat) :
    ∃ (y : GameInput) (g : InputFormula y.players.val y.atoms.val),
      y.game.transitionCount = q+1 ∧ g.decode.nodeCount = n+2 ∧
      strategic (Instructions.code g) = 1 ∧
      ∀ (c : MenuCache.Cache) (r : IndexKernel.Input) (i j o : Bank)
        (z : Image) (clock : Nat), clock ≤ a*y.game.transitionCount*g.decode.nodeCount →
          run ⟨dense y,r,i,j,o⟩ (.prepared c) z g clock = none := by
  let k := a*(q+1)*(n+2)
  let y := loops k q n
  let g : InputFormula (k+1) 1 := .next (Vector.replicate (k+1) false) (chain (k+1) n)
  have len : g.decode.nodeCount = n+2 := by
    simp [g,InputFormula.decode,Formula.nodeCount,MenuForced.length]
  have one : strategic (Instructions.code g) = 1 := by
    change strategic (Instructions.code (chain (k+1) n)) + 1 = 1
    rw [noneInChain]
  refine ⟨y,g,profiles ..,len,one,?_⟩
  intro c r i j o z clock h
  apply timeout
  change clock ≤ a*y.game.transitionCount*g.decode.nodeCount at h
  rw [profiles,len] at h
  change clock ≤ k at h
  change clock < cost (Instructions.code g)
  rw [cost,one,Nat.mul_one]
  omega

end ATL.Complexity.TreeSeparation
