import ATL.Complexity.ActiveBound

/-! The executable query uses only input headers for its fuel.
Preparation witnesses show that the input contract is inhabited
for every game and every query, with one shared game representation. -/
namespace ATL.Complexity.ActiveAnswer
open Encoding WordPath PathEmbedding SharedTable ATLBound
open PrefixImage (Image Represents)
open IndexMemory (Bank)
open ActiveMachine
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount
variable (c : MenuCache.Cache) (labels : Bank) (b : Image)
  (u : IndexKernel.Input) (ids bits out : Bank)
local notation "X" => ActiveSchedule.Input.mk (k := K) (p := P)
  (Dense.targets (dense x)) c labels b u
local notation "B" => LabelSchedule.limit K Q P M b.size
local notation "L" => FetchMachine.limit K Q P M b.size

def evaluate {k q p : Nat} (data : ActiveSchedule.Input k q p)
    (ids bits out : Bank) :=
  run data out ids bits (477*data.directory.volume*data.code.size)

theorem correct (ok : MenuCache.Valid x c) (rep : Represents b f)
    (lab : LabelBank.Holds (spec x).labels labels) (s : Fin Q) :
    (evaluate X ids bits out).map (fun w => w s.val) = some 1 ↔
      x.game.toModel.Satisfies f.decode s := by
  rw [evaluate,ok.1,rep.1,Instructions.code_length]
  exact answer x f (ActiveBound.solve x f c labels b u ids bits out ok rep lab) s

theorem available (t : MenuBanks.Table) (scratch : Bank) :
    ∃ cache bank, MenuCache.build (dense x) t = some cache ∧
      LabelConvert.run (dense x).labels scratch = bank ∧ MenuCache.Valid x cache ∧
      LabelBank.Holds (spec x).labels bank ∧
      ∀ (g : InputFormula K P) (old : Image),
        ∃ image, TreeCompile.run old g (PrefixCompile.bound K g.decode.nodeCount) = some image ∧
          Represents image g ∧ ∀ (a : IndexKernel.Input) (i j o : Bank),
            ActiveBound.Query x g cache bank image a i j o (477*M*g.decode.nodeCount) := by
  obtain ⟨cache,eq,h⟩ := MenuCache.built x t
  have lab := (LabelConvert.correct (dense x).labels scratch).1
  refine ⟨cache,_,eq,rfl,h,lab,?_⟩
  intro g old
  obtain ⟨image,e,r,_⟩ := TreeCompile.ready old g _ (TreeCompile.enough g)
  exact ⟨image,e,r,fun a i j o => ActiveBound.solve x g cache _ image a i j o h r lab⟩

end ATL.Complexity.ActiveAnswer
