import ATL.Complexity.MenuPorts

/-! Bind the scan and walk directly to the prepared player and
radix handles. The guarded graph uses the same control and registers. -/
namespace ATL.Complexity.MenuReader
open Encoding SharedTable EndpointDirectory
variable {k q p : Nat} (d : Dense k q p) (t : MenuBanks.Table)
  (a : Fin k → Bool) (s : Fin q)
open MenuPorts
open RowWriter (Reg)
open WordISA (zero)
open StrategicJob (Mode)

def width : WordISA.State WidthCode.PC :=
  ⟨.test,{zero with j := 1},⟨⟨WordRegion.zero,WordRegion.zero⟩,ports d t a s,
    WordRegion.zero,WordRegion.zero,WordRegion.zero⟩⟩

def walk (u : PrefixMachine.Stack) (c : EndpointPair.Cursor) : WordISA.State WalkCode.PC :=
  ⟨.down,{zero with i := (t s.val).size,v := c.left},⟨c.mem,ports d t a s,
    fun j => (u j).1,fun j => (u j).2,WordRegion.zero⟩⟩

variable (z : RegionProgram.State) (mode : Mode) (m : Nat)

def tick : Reg q → Reg q
  | .load i b c u =>
    if h : i < q then .read ⟨i,h⟩ b c u (GuardCode.init z mode) else .done b c
  | .read i b c u v =>
    let g := GuardCode.cpu z i
    if g.halt v then .width i b c u (v.f.v == 1) (width d t a i)
    else .read i b c u (g.tick v)
  | .width i b c u keep v =>
    let g := WordISA.machine (args t i m b) WidthCode.code
    if g.halt v then .walk i b v.f.j keep (walk d t a i u c)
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

variable {v : Data q p} (h : Matches d t v)
include h

theorem same : tick d t a z mode m = RowWriter.tick v a z mode m := by
  funext r
  cases r with
  | read i b c u f =>
    simp only [tick,width,agree d t a i h m b (f.f.v == 1)]
    rfl
  | width i b c u keep f =>
    have e : (t i.val).size = (RowWriter.row v a m i b keep).height :=
      congrArg WordISA.Args.top (arguments d t a i h m b keep)
    simp only [tick,walk,agree d t a i h m b keep,arguments d t a i h m b keep,e]
    rfl
  | walk i b w keep f =>
    simp only [tick,arguments d t a i h m b keep]
    rfl
  | _ => rfl

end ATL.Complexity.MenuReader
