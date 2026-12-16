import ATL.Complexity.MenuQuery

/-! A single successful setup supports every formula over this
signature. Each query may start with unrelated dirty output banks. -/
namespace ATL.Complexity.MenuReuse
open MenuQuery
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

def run {k q p : Nat} (c : Cache) (y : NextDriver.Input k q p) (clock : Nat) : Option Bank :=
  match execute (machine y) clock (init c y) with
  | .projecting ⟨.done,_,m⟩ => some m.tmp
  | _ => none

theorem agree (h : Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (clock : Nat) (room : budget Q M N ≤ clock) :
    ∃ w, run c Y clock = some w ∧
      (∀ i : Fin Q, w i.val = (RegionEval.eval x f).bits[i.val].toNat) ∧
      ∀ j, Q ≤ j → w j = out j := by
  obtain ⟨_,l,_,_,w,p,e,o⟩ := path x c d u ids bits out f h labels targets
  rw [SparseEval.agree] at e
  exact ⟨w,by rw [run,stops p rfl (Nat.le_trans l room)]; rfl,e,o⟩

theorem semantic (h : Valid x c) (labels : d.labels = (dense x).labels)
    (targets : d.targets = (dense x).targets) (s : Fin Q) :
    (run c Y (469*c.volume*N)).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  obtain ⟨w,h',e,_⟩ := agree x c d u ids bits out f h labels targets _ (upper x f)
  rw [h.1,h',Option.map_some,Option.some.injEq,e,← RegionEval.semantic x f s]
  change (RegionEval.eval x f).bits[s.val].toNat = 1 ↔ (RegionEval.eval x f).bits[s.val] = true
  cases (RegionEval.eval x f).bits[s.val] <;> decide

theorem all (t : MenuBanks.Table) :
    ∃ cache, build (dense x) t = some cache ∧ cache.volume = M ∧
      ∀ (y : Dense K Q x.atoms.val), y.labels = (dense x).labels →
        y.targets = (dense x).targets →
        ∀ (a : IndexKernel.Input) (i b o : Bank)
          (g : InputFormula K x.atoms.val) (s : Fin Q),
          (run cache ⟨y,RegionRoot.code g,a,i,b,o⟩ (469*cache.volume*g.decode.nodeCount)).map
            (fun w => w s.val) = some 1 ↔ x.game.toModel.Satisfies g.decode s := by
  obtain ⟨z,e,h⟩ := built x t
  exact ⟨z,e,h.1,fun y l r a i b o g s => semantic x z y a i b o g h l r s⟩

end ATL.Complexity.MenuReuse
