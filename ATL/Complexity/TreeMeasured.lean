import ATL.Complexity.MaskTraffic

/-! Isolate the exact price of compiling and fetching the formula
when starting with the same game cache and work banks. -/
namespace ATL.Complexity.TreeMeasured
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
open MenuClock
variable (c : MenuCache.Cache)
local notation "Y" => NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out

theorem difference (h : MenuCache.Valid x c) :
    ∃ n, First (MenuPipeline.machine Y) (MenuQuery.init c Y) n ∧
      First (machine D (.prepared c)) (.building (TreeCompile.initial old f))
        (n + 11*N + (4*K+2)*PrefixBuildTrace.strategic (Instructions.code f) + 4) := by
  have a := (PrefixCompile.complete old f).2.2.2.1
  obtain ⟨n,k,g,v,w,p,r,_⟩ :=
    FetchQuery.coupled x c (dense x) u ids bits out f _ h rfl rfl a
  let b := PrefixAppend.emit (PrefixCompile.reset old) (Instructions.code f)
  have len : b.size = N := a.1.trans (Instructions.code_length f)
  have low : (N)+K+P+5 ≤ B := by unfold FetchMachine.limit NextScheduler.bound; omega
  have y := liftPath (compiler D (.prepared c) low) (TreeCompile.path old f)
  have z := liftPath (evaluation D (.prepared c) b
    (show FetchMachine.limit K Q P M b.size ≤ B by rw [len]; exact Nat.le_refl _)) p
  have sz : b.size ≤ B := by omega
  have both := join y (.step rfl sz z)
  refine ⟨n,of_path r rfl,?_⟩
  rw [show n + 11*N + (4*K+2)*PrefixBuildTrace.strategic (Instructions.code f) + 4 =
      C + (n+6*N+2+1) by rw [PrefixBuildTrace.cost,Instructions.code_length]; omega]
  exact of_path both rfl

theorem sizeClock (t : MenuBanks.Table) (g : Image) (s : Fin Q) :
    let clock := 4*(encodeGame x).length+2+485*M*x.formula.decode.nodeCount
    (run D (.dense t) g x.formula clock).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies x.formula.decode s := by
  apply TreeAnswer.semantic x (.dense t) u ids bits out x.formula g trivial
  have m := MenuSize.dense x
  unfold MenuSize.rows at m
  have a := TreeCost.upper x.formula
  have z := FetchDense.upper x x.formula
  rw [TreePath.allowance,encodeGame_length]
  omega

end ATL.Complexity.TreeMeasured
