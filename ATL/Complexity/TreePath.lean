import ATL.Complexity.TreeDriver

namespace ATL.Complexity.TreePath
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

def Ready (x : GameInput) : Entry → Prop
  | .dense _ => True
  | .prepared c => MenuCache.Valid x c

def allowance (k q m n : Nat) : Entry → Nat
  | .dense _ => FetchDense.budget k q m n
  | .prepared _ => FetchQuery.budget q m n

theorem suffix (h : Ready x e) (b : Image) (r : PrefixImage.Represents b f) :
    ∃ n ≤ allowance K Q M N e, ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (FetchDriver.machine (input D b)) (B) (launch D e b) n
        (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have l := r.1.trans (Instructions.code_length f)
  cases e with
  | dense t =>
    have p := FetchDense.path x t u ids bits out f b r
    rw [l] at p
    exact p
  | prepared c =>
    obtain ⟨n,k,g,v,w,p,_,a,o⟩ :=
      FetchQuery.coupled x c (dense x) u ids bits out f b h rfl rfl r
    rw [l] at p
    refine ⟨n+6*N+2,?_,g,v,w,p,a,o⟩
    unfold MenuQuery.budget at k
    rw [Nat.add_mul] at k
    rw [allowance,FetchQuery.budget,Nat.add_mul]
    omega

theorem path (h : Ready x e) :
    ∃ n ≤ C+1+allowance K Q M N e, ∃ (b : Image) (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path (machine D e) (B) (.building (TreeCompile.initial old f)) n
        (.evaluating b (.projecting ⟨.done,g,RootCopy.memory v w⟩)) ∧
      PrefixImage.Represents b f ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have low : (N)+K+P+5 ≤ B := by unfold FetchMachine.limit NextScheduler.bound; omega
  have a := liftPath (compiler D e low) (TreeCompile.path old f)
  have r := (PrefixCompile.complete old f).2.2.2.1
  obtain ⟨n,k,g,v,w,p,l,o⟩ := suffix x e u ids bits out f h _ r
  have len := r.1.trans (Instructions.code_length f)
  have sz : (PrefixAppend.emit (PrefixCompile.reset old) (Instructions.code f)).size ≤ B := by
    rw [len]; omega
  exact ⟨C+(n+1),by omega,_,g,v,w,join a (.step rfl sz
    (liftPath (evaluation D e _ (Nat.le_refl _)) p)),r,l,o⟩

end ATL.Complexity.TreePath
