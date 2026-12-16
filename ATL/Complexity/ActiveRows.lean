import ATL.Complexity.MenuReader

/-! A row controller whose only game arguments are the active directory
and the successor rows. This interface cannot consult dense menus. -/
namespace ATL.Complexity.ActiveRows
open SharedTable
abbrev Targets (q : Nat) := Vector (Array (Fin q)) q
variable {k q p : Nat} (targets : Targets q) (t : MenuBanks.Table)
  (a : Fin k → Bool) (s : Fin q)
open MenuPorts (args)
open RowWriter (Reg)
open WordISA (zero)
open StrategicJob (Mode)

def ports : IndexMemory.Rows :=
  let r := t s.val
  ⟨fun j => if j < r.size then r.player j else 0,
   fun j => if j < r.size then r.radix j else 2,
   fun j => (ProposalStream.mask a j).toNat,
   fun j => (targets[s.val][j]?.getD s).val⟩

def width : WordISA.State WidthCode.PC :=
  ⟨.test,{zero with j := 1},⟨⟨WordRegion.zero,WordRegion.zero⟩,ports targets t a s,
    WordRegion.zero,WordRegion.zero,WordRegion.zero⟩⟩

def walk (u : PrefixMachine.Stack) (c : EndpointPair.Cursor) : WordISA.State WalkCode.PC :=
  ⟨.down,{zero with i := (t s.val).size,v := c.left},⟨c.mem,ports targets t a s,
    fun j => (u j).1,fun j => (u j).2,WordRegion.zero⟩⟩

variable (z : RegionProgram.State) (mode : Mode) (m : Nat)

def tick : Reg q → Reg q
  | .load i b c u =>
    if h : i < q then .read ⟨i,h⟩ b c u (GuardCode.init z mode) else .done b c
  | .read i b c u v =>
    let g := GuardCode.cpu z i
    if g.halt v then .width i b c u (v.f.v == 1) (width targets t a i)
    else .read i b c u (g.tick v)
  | .width i b c u keep v =>
    let g := WordISA.machine (args t i m b) WidthCode.code
    if g.halt v then .walk i b v.f.j keep (walk targets t a i u c)
    else .width i b c u keep (g.tick v)
  | .walk i b w keep v =>
    let g := WordISA.machine (args t i m b) (WalkCode.code keep)
    if g.halt v then .exit i b v.f.v (RowExit.init w v.m)
    else .walk i b w keep (g.tick v)
  | .exit i b r v =>
    let g := RowExit.cpu i.val b
    if g.halt v then .load v.f.i v.f.j ⟨v.m.input,r⟩ (fun j => (v.m.ids j,v.m.bits j))
    else .exit i b r (g.tick v)
  | v => v

theorem same (d : Dense k q p) :
    tick d.targets t a z mode m = MenuReader.tick d t a z mode m := by
  funext r
  cases r <;> rfl

end ATL.Complexity.ActiveRows
