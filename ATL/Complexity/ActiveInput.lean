import ATL.Complexity.ActiveSize

/-! A representation test stated using live words alone. In particular
the directory may have any tail and contains no formula answers. -/
namespace ATL.Complexity.ActiveInput
open Encoding SharedTable ActiveSchedule
open MenuBanks (Row)
open ActiveMenus (Entry)
variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "K" => x.players.val
local notation "P" => x.atoms.val
variable (f : InputFormula x.players.val x.atoms.val)
local notation "N" => f.decode.nodeCount

def Contents (r : Row) (v : Array Entry) :=
  r.size = v.size ∧ ∀ j (h : j < v.size),
    r.player j = v[j].player ∧ r.radix j = v[j].radix

theorem overlay (r : Row) (v : Array Entry) :
    Contents r v ↔ ∃ old, r = MenuBanks.overlay old v := by
  constructor
  · rintro ⟨len,live⟩
    refine ⟨r,?_⟩
    cases r with
    | mk size a b =>
      simp only [MenuBanks.overlay,Row.mk.injEq]
      refine ⟨len,?_,?_⟩
      · funext j
        split
        · exact (live j ‹_›).1
        · rfl
      · funext j
        split
        · exact (live j ‹_›).2
        · rfl
  · rintro ⟨old,rfl⟩
    exact ⟨rfl,fun j h => by simp [MenuBanks.overlay,h]⟩

structure Represents (d : Input K Q P) : Prop where
  volume : d.directory.volume = M
  successors : d.targets = (dense x).targets
  menus : ∀ i : Fin Q, Contents (d.directory.rows i.val)
    (EndpointDirectory.pack (spec x)).dirs[i.val]
  labels : LabelBank.Holds (spec x).labels d.labels
  formula : PrefixImage.Represents d.code f

variable {x f} {d : Input x.players.val x.states.val x.atoms.val}

theorem cache (h : Represents x f d) : MenuCache.Valid x d.directory :=
  ⟨h.volume,rfl,rfl,fun i => (overlay _ _).mp (h.menus i)⟩

theorem size (h : Represents x f d) :
    ActiveSize.gameWords d ≤ 6*x.game.transitionCount+x.states.val*x.atoms.val := by
  have a := ActiveSize.capacity x d.directory (cache h) d.labels d.code d.endpoints
  rw [← h.successors] at a
  exact a

theorem existsInput (x : GameInput) (f : InputFormula x.players.val x.atoms.val)
    (t : MenuBanks.Table) (scratch : IndexMemory.Bank) (old : PrefixImage.Image)
    (u : IndexKernel.Input) :
    ∃ d, Represents x f d ∧ d.endpoints = u ∧
      MenuCache.build (dense x) t = some d.directory ∧
      LabelConvert.run (dense x).labels scratch = d.labels ∧
      TreeCompile.run old f (PrefixCompile.bound x.players.val f.decode.nodeCount) = some d.code := by
  obtain ⟨c,b,e,r,v,l,g⟩ := ActiveAnswer.available x t scratch
  obtain ⟨image,j,h,_⟩ := g f old
  exact ⟨⟨(dense x).targets,c,b,image,u⟩,
    ⟨v.1,rfl,fun i => (overlay _ _).mpr (v.2.2.2 i),l,h⟩,rfl,e,r,j⟩

end ATL.Complexity.ActiveInput
