import ATL.Complexity.RootProjection

/-! A single transition system for preparation, the expanded schedule
and output. The setup phase discovers the table volume at run time.
The outer bound dominates every local legality certificate. -/
namespace ATL.Complexity.NextDriver
open Encoding SharedTable EndpointDirectory WordPath PathEmbedding
open Instructions (Op)
variable {k q p : Nat}

inductive State (k q p : Nat) where
  | preparing (v : DenseMachine.Reg q)
  | evaluating (d : Data q p) (m : Nat) (v : NextScheduler.State k q)
  | projecting (v : WordISA.State RootCopy.PC)
  | failed

structure Input (k q p : Nat) where
  data : Dense k q p
  code : Array (Op k p)
  endpoints : IndexKernel.Input
  ids : IndexMemory.Bank
  bits : IndexMemory.Bank
  output : IndexMemory.Bank

variable (x : Input k q p)

def enter : DenseMachine.Reg q → State k q p
  | .done a =>
    if h : a.rows.size = q then
      .evaluating ⟨⟨a.rows,h⟩,x.data.labels,x.data.targets⟩ a.m
        (.fetch (RegionRoot.init x.ids x.bits))
    else .failed
  | _ => .failed

def project : NextScheduler.State k q → State k q p
  | .done s => .projecting (RootCopy.init s.mem x.output)
  | _ => .failed

def tick : State k q p → State k q p
  | .preparing v =>
    let z := DenseMachine.machine x.data
    if z.halt v then enter x v else .preparing (z.tick v)
  | .evaluating d m v =>
    let z := NextScheduler.machine d m x.endpoints x.code
    if z.halt v then project x v else .evaluating d m (z.tick v)
  | .projecting v => .projecting ((RootCopy.cpu q).tick v)
  | .failed => .failed

def legal (B : Nat) : State k q p → Prop
  | .preparing v =>
    let z := DenseMachine.machine x.data
    q ≤ B ∧ (z.halt v = false → ∃ b ≤ B, z.legal b v)
  | .evaluating d m v =>
    let z := NextScheduler.machine d m x.endpoints x.code
    NextScheduler.bound k q m x.code.size ≤ B ∧
      (z.halt v = false → z.legal (NextScheduler.bound k q m x.code.size) v)
  | .projecting v => (RootCopy.cpu q).legal B v
  | .failed => False

def machine : Machine (State k q p) := ⟨tick x,legal x,fun s => match s with
  | .preparing _ | .evaluating .. => false
  | .projecting v => (RootCopy.cpu q).halt v
  | .failed => true⟩

variable {B b : Nat}

theorem setup (l : b ≤ B) (h : q ≤ B) :
    Embeds (DenseMachine.machine x.data) (machine x) b B State.preparing where
  live _ _ := rfl
  legal _ _ ok := ⟨h,fun _ => ⟨b,l,ok⟩⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem schedule (d : Data q p) (m : Nat) (l : NextScheduler.bound k q m x.code.size ≤ B) :
    Embeds (NextScheduler.machine d m x.endpoints x.code) (machine x)
      (NextScheduler.bound k q m x.code.size) B (State.evaluating d m) where
  live _ _ := rfl
  legal _ _ ok := ⟨l,fun _ => ok⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem projection : Embeds (RootCopy.cpu q) (machine x) B B State.projecting where
  live _ e := e
  legal _ _ ok := ok
  tick _ _ := rfl

end ATL.Complexity.NextDriver
