import ATL.Complexity.MenuSetup

/-! No packed entry array is built at the handoff. The default
values outside the prefix agree with the total specification ports. -/
namespace ATL.Complexity.MenuPorts
open Encoding SharedTable EndpointDirectory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (a : Fin k → Bool) (s : Fin q)

def ports : IndexMemory.Rows :=
  let r := t s.val
  ⟨fun j => if j < r.size then r.player j else 0,
   fun j => if j < r.size then r.radix j else 2,
   fun j => (ProposalStream.mask a j).toNat,
   fun j => (d.targets[s.val][j]?.getD s).val⟩

def args (t : MenuBanks.Table) (s : Fin q) (m b : Nat) : WordISA.Args :=
  ⟨m,b,q,(t s.val).size,s.val⟩

def Matches (v : Data q p) :=
  v.labels = d.labels ∧ v.targets = d.targets ∧
  ∀ i : Fin q, ∃ old, t i.val = MenuBanks.overlay old v.dirs[i.val]

theorem ready (x : GameInput) :
    Matches (dense x) (MenuController.prepared (dense x) t x.states.val) (pack (spec x)) :=
  ⟨rfl,rfl,fun i => ⟨t i.val,MenuSetup.row x t i⟩⟩

theorem live (j : Nat) (h : j < (t s.val).size) :
    (ports d t a s).head j = (t s.val).player j ∧
    (ports d t a s).degree j = (t s.val).radix j := by simp [ports,h]

variable {v : Data q p} (h : Matches d t v) (m b : Nat) (keep : Bool)
include h

theorem arguments : args t s m b = WalkCode.args (RowWriter.row v a m s b keep) := by
  obtain ⟨old,e⟩ := h.2.2 s
  unfold args
  rw [e]
  rfl

theorem agree : ports d t a s = WalkCode.ports (RowWriter.row v a m s b keep) := by
  obtain ⟨old,e⟩ := h.2.2 s
  simp only [ports,e,MenuBanks.overlay,WalkCode.ports,RowWriter.row,config,EndpointDirectory.get,
    Nat.add_sub_cancel,h.2.1,IndexMemory.Rows.mk.injEq,and_true]
  constructor <;> funext j <;> by_cases l : j < v.dirs[s.val].size
  all_goals simp [l]

end ATL.Complexity.MenuPorts
