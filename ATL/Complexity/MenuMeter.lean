import ATL.Complexity.MenuReuse

/-! Count live transitions of a clocked execution. In particular,
unused fuel after halt contributes nothing to the meter. -/
namespace ATL.Complexity.MenuMeter
open WordPath
variable {α : Type} (a : Machine α)

def ticks : Nat → α → Nat
  | 0, _ => 0
  | n+1, z => if a.halt z then 0 else ticks n (a.tick z)+1

theorem measure {B n r : Nat} {s z : α} (p : Path a B s n z) (h : a.halt z = true)
    (room : n ≤ r) : ticks a r s = n := by
  induction p generalizing r with
  | refl => cases r <;> simp [ticks,h]
  | step live _ _ ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [ticks,if_neg (by simp [live]),ih h (by omega)]

open Encoding SharedTable MenuCache
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val

def buildTime {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table) :=
  ticks (MenuController.machine d) (q*(7*k+6)+1) (.load 0 0 t)

def queryTime {k q p : Nat} (c : Cache) (y : NextDriver.Input k q p) :=
  ticks (MenuPipeline.machine y) (469*c.volume*y.code.size) (MenuQuery.init c y)

theorem setup (t : MenuBanks.Table) :
    buildTime (dense x) t = Q*(4*K+6)+3*MenuVolume.active (dense x)+1 := by
  rw [buildTime,measure _ (MenuSetup.path x t) rfl (MenuSetup.bounds _).2,MenuVolume.exactTime]

theorem query (c : Cache) (h : Valid x c) (u : IndexKernel.Input)
    (ids bits out : IndexMemory.Bank) (f : InputFormula K x.atoms.val) :
    let y := NextDriver.Input.mk (dense x) (RegionRoot.code f) u ids bits out
    let j := queryTime c y
    j ≤ 469*M*f.decode.nodeCount ∧
      MenuClock.First (MenuPipeline.machine y) (MenuQuery.init c y) j := by
  obtain ⟨n,k,g,v,w,p,_⟩ := MenuQuery.path x c (dense x) u ids bits out f h rfl rfl
  have room := Nat.le_trans k (MenuQuery.upper x f)
  dsimp only [queryTime]
  rw [RegionRoot.length,h.1,measure _ p rfl room]
  exact ⟨room,MenuClock.of_path p rfl⟩

end ATL.Complexity.MenuMeter
