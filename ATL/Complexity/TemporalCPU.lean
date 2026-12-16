import ATL.Complexity.TemporalStore

/-! The caller holds the region banks and a saved register file.
Each phase runs its own word code. A transfer changes which bank
handles are attached to the ports, without copying their contents. -/
namespace ATL.Complexity.TemporalCPU
open WordISA WordPath IndexMemory TemporalPorts
variable (a : Args) (m : Mem) (player : Bool) {B : Nat}
open PathEmbedding

inductive State where
  | entry (z : Config)
  | index (f : File) (z : DualPass.State)
  | counter (f : File) (z : WorkCode.Config)
  | copy (z : Config)

variable (g : IndexBuild.Store) (w : PendingStack.Work)

def args (f : File) := {a with row := f.src}
def start := State.entry ⟨.start,zero,m⟩
def finished : DualPass.State → IndexBuild.Store
  | .done t => t
  | .active .. => WordRegion.store

def tick : State → State
  | .entry z =>
    if (cpu a player).halt z then .index z.f (DualPass.enter m.input false g)
    else .entry ((cpu a player).tick z)
  | .index f z =>
    let p := DualPass.machine a m.input
    if p.halt z then .counter f (WorkFinish.start (finished z) m.bits w)
    else .index f (p.tick z)
  | .counter f z =>
    let p := WorkCode.cpu (args a f) player
    if p.halt z then .copy ⟨.first,f,{m with tmp := z.m.ids}⟩
    else .counter f (p.tick z)
  | .copy z => .copy ((cpu a player).tick z)

def machine : Machine State where
  tick := tick a m player g w
  halt s := match s with
    | .copy z => (cpu a player).halt z
    | _ => false
  legal b s := match s with
    | .entry z => (cpu a player).halt z = false → (cpu a player).legal b z
    | .index _ z => (DualPass.machine a m.input).halt z = false →
        (DualPass.machine a m.input).legal b z
    | .counter f z => (WorkCode.cpu (args a f) player).halt z = false →
        (WorkCode.cpu (args a f) player).legal b z
    | .copy z => (cpu a player).legal b z

local notation "M" => machine a m player g w

theorem entry : Embeds (cpu a player) M B B State.entry where
  live _ _ := rfl
  legal _ _ h := fun _ => h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem index (f : File) :
    Embeds (DualPass.machine a m.input) M B B (State.index f) where
  live _ _ := rfl
  legal _ _ h := fun _ => h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem counter (f : File) :
    Embeds (WorkCode.cpu (args a f) player) M B B (State.counter f) where
  live _ _ := rfl
  legal _ _ h := fun _ => h
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem copy : Embeds (cpu a player) M B B State.copy where
  live _ e := e
  legal _ _ h := h
  tick _ _ := rfl

def fuel := 63*a.n+78*a.e+6*a.q+58
def run := execute M (fuel a) (start m)

def output (a : Args) (player : Bool) : State → RegionBank.Mem
  | .copy z => TemporalStore.result a z.m player
  | _ => ⟨0,WordRegion.zero,WordRegion.zero⟩

end ATL.Complexity.TemporalCPU
