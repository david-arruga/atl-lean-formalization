import ATL.Complexity.MenuSize

/-! A reusable directory and the actual profile total. The constructor
knows only the dimensions of the dense input, not its volume. -/
namespace ATL.Complexity.MenuCache
open Encoding SharedTable WordPath EndpointDirectory

structure Cache where
  rows : MenuBanks.Table
  volume : Nat

variable {k q p : Nat}
def build (d : Dense k q p) (t : MenuBanks.Table) : Option Cache :=
  match execute (MenuController.machine d) (q*(7*k+6)+1) (.load 0 0 t) with
  | .done m r => some ⟨r,m⟩
  | _ => none

variable (x : GameInput)
local notation "Q" => x.states.val
local notation "M" => x.game.transitionCount
local notation "D" => pack (spec x)

def Valid (c : Cache) :=
  c.volume = M ∧ MenuPorts.Matches (dense x) c.rows D

theorem built (t : MenuBanks.Table) :
    ∃ c, build (dense x) t = some c ∧ Valid x c := by
  rw [build,MenuSetup.correct x t _ (Nat.le_refl _)]
  exact ⟨_,rfl,rfl,MenuPorts.ready t x⟩

theorem reusable {c : Cache} (h : Valid x c)
    (d : Dense x.players.val Q x.atoms.val)
    (labels : d.labels = (dense x).labels) (targets : d.targets = (dense x).targets) :
    MenuPorts.Matches d c.rows D :=
  ⟨h.2.1.trans labels.symm,h.2.2.1.trans targets.symm,h.2.2.2⟩

end ATL.Complexity.MenuCache
