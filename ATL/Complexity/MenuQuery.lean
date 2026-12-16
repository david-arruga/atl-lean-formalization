import ATL.Complexity.MenuCache

/-! Queries begin after preparation. The input type retains the old
menu field, but its contents may now be replaced arbitrarily. -/
namespace ATL.Complexity.MenuQuery
open MenuCache
def init {k q p : Nat} (c : Cache) (y : NextDriver.Input k q p) : MenuPipeline.State k q :=
  .evaluating c.rows c.volume (.fetch (RegionRoot.init y.ids y.bits))

open Encoding EndpointDirectory SharedTable WordPath IndexMemory MenuPipeline MenuCache
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "D" => pack (spec x)
variable (c : Cache) (d : Dense x.players.val x.states.val x.atoms.val)
  (u : IndexKernel.Input) (ids bits out : Bank) (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
local notation "Y" => NextDriver.Input.mk d (RegionRoot.code f) u ids bits out
local notation "Bound" => NextScheduler.bound K Q M f.decode.nodeCount
local notation "A" => machine Y
local notation "Start" => init c Y
open PathEmbedding

def budget (q m n : Nat) := (396*m+62)*n+5*q+6

theorem path (h : Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) :
    ∃ n ≤ budget Q M N, ∃ (g : WordISA.File) (v : RegionBank.Mem) (w : Bank),
      Path A (Bound) Start n (.projecting ⟨.done,g,RootCopy.memory v w⟩) ∧
      (∀ i : Fin Q, w i.val = (SparseEval.eval x f)[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  have sm := DenseArena.states x.game
  have up : NextScheduler.bound K Q M (RegionRoot.code f).size ≤ Bound := by
    rw [RegionRoot.length]; exact Nat.le_refl _
  have ok := reusable x h d labels targets
  obtain ⟨n,k,v,p,st,b⟩ := IndexedRoot.path x u ids bits f
  have p' : Path (IndexedScheduler.machine D M u (RegionRoot.code f))
      (NextScheduler.bound K Q M (RegionRoot.code f).size)
      (.fetch (RegionRoot.init ids bits)) n (.done ⟨N,v⟩) := by
    rw [RegionRoot.length]; exact p
  have a := liftPath (schedule Y _ D M ok up) p'
  obtain ⟨g,w,r,e,o⟩ := RootProjection.path Q v out st b
    (B := Bound) (by unfold NextScheduler.bound; omega)
  unfold init
  rw [h.1]
  refine ⟨n+(5*Q+4+1),?_,g,v,w,join a (.step rfl
    ⟨up,D,ok,by intro _ l; contradiction⟩ (liftPath (projection Y) r)),e,o⟩
  unfold budget
  unfold IndexedRoot.fuel at k
  omega

theorem upper : budget Q M N ≤ 469*M*N := by
  have sm := DenseArena.states x.game
  have pos := x.states.property
  have h : 0 < N := by cases f.decode <;> simp [Formula.nodeCount]
  have low : 1 ≤ M := by omega
  have l := Nat.le_mul_of_pos_right M h
  have r := Nat.le_mul_of_pos_left (N) low
  rw [budget,Nat.add_mul,Nat.mul_assoc 396,Nat.mul_assoc 469]
  omega

end ATL.Complexity.MenuQuery
