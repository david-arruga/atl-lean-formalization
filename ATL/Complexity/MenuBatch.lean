import ATL.Complexity.MenuMeter

/-! Sum the actual first-halt times of independent calls on a shared
directory. List management and compilation are outside this sum. -/
namespace ATL.Complexity.MenuBatch
open Encoding SharedTable MenuMeter MenuCache
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "F" => InputFormula x.players.val x.atoms.val
variable (c : Cache) (u : IndexKernel.Input) (ids bits out : IndexMemory.Bank)
local notation "Y" => fun f : F => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out

def nodes {k p : Nat} (fs : List (InputFormula k p)) :=
  (fs.map fun f => f.decode.nodeCount).sum

def total (fs : List F) := (fs.map fun f => queryTime c (Y f)).sum

theorem calls (h : Valid x c) (fs : List F) :
    total x c u ids bits out fs ≤ 469*M*nodes fs := by
  induction fs with
  | nil => simp [total,nodes]
  | cons f fs ih =>
    have b := (query x c h u ids bits out f).1
    simp only [total,nodes,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add b ih

theorem shared (t : MenuBanks.Table) :
    ∃ z, build (dense x) t = some z ∧
      (∀ fs : List F, buildTime (dense x) t + total x z u ids bits out fs ≤
        4*(Q*K)+3*Q+3*M+1+469*M*nodes fs) ∧
      ∀ (f : F) (s : Fin Q),
        (MenuReuse.run z (Y f) (469*z.volume*(Y f).code.size)).map (fun w => w s.val) =
          some 1 ↔ x.game.toModel.Satisfies f.decode s := by
  obtain ⟨z,e,h⟩ := built x t
  refine ⟨z,e,fun fs => Nat.add_le_add ?_ (calls x z u ids bits out h fs),?_⟩
  · have b := MenuVolume.bound x
    rw [setup,Nat.mul_add Q,Nat.mul_left_comm Q 4]
    omega
  · intro f s
    dsimp only
    rw [RegionRoot.length]
    exact MenuReuse.semantic x z (dense x) u ids bits out f h rfl rfl s

end ATL.Complexity.MenuBatch
