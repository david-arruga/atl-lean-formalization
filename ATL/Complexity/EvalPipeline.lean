import ATL.Complexity.StrategicRoot

/-! Plug a schedule into the existing setup and projection contracts.
The state type and transition function of the inner controller are
parameters. Only the completed stack memory crosses into readout. -/
namespace ATL.Complexity.EvalPipeline
open Encoding SharedTable EndpointDirectory WordPath PathEmbedding
open Instructions (Op)
variable {k q p : Nat}

structure Schedule (k q p : Nat) (α : Type) where
  init : IndexMemory.Bank → IndexMemory.Bank → α
  program : Data q p → Nat → IndexKernel.Input → Array (Op k p) → Machine α
  finish : α → Option RegionBank.Mem

inductive State (q p : Nat) (α : Type) where
  | preparing (v : DenseMachine.Reg q)
  | evaluating (d : Data q p) (m : Nat) (v : α)
  | projecting (v : WordISA.State RootCopy.PC)
  | failed

variable {α : Type} (sched : Schedule k q p α) (x : NextDriver.Input k q p)

def enter (sched : Schedule k q p α) (x : NextDriver.Input k q p) : DenseMachine.Reg q → State q p α
  | .done a =>
    if h : a.rows.size = q then
      .evaluating ⟨⟨a.rows,h⟩,x.data.labels,x.data.targets⟩ a.m (sched.init x.ids x.bits)
    else .failed
  | _ => .failed

def project (sched : Schedule k q p α) (x : NextDriver.Input k q p) (v : α) : State q p α :=
  match sched.finish v with
  | some mem => .projecting (RootCopy.init mem x.output)
  | none => .failed

def tick : State q p α → State q p α
  | .preparing v =>
    let z := DenseMachine.machine x.data
    if z.halt v then enter sched x v else .preparing (z.tick v)
  | .evaluating d m v =>
    let z := sched.program d m x.endpoints x.code
    if z.halt v then project sched x v else .evaluating d m (z.tick v)
  | .projecting v => .projecting ((RootCopy.cpu q).tick v)
  | .failed => .failed

def legal (B : Nat) : State q p α → Prop
  | .preparing v =>
    let z := DenseMachine.machine x.data
    q ≤ B ∧ (z.halt v = false → ∃ b ≤ B, z.legal b v)
  | .evaluating d m v =>
    let z := sched.program d m x.endpoints x.code
    NextScheduler.bound k q m x.code.size ≤ B ∧
      (z.halt v = false → z.legal (NextScheduler.bound k q m x.code.size) v)
  | .projecting v => (RootCopy.cpu q).legal B v
  | .failed => False

def machine : Machine (State q p α) := ⟨tick sched x,legal sched x,fun s => match s with
  | .preparing _ | .evaluating .. => false
  | .projecting v => (RootCopy.cpu q).halt v
  | .failed => true⟩

variable {B b : Nat}

theorem setup (l : b ≤ B) (h : q ≤ B) :
    Embeds (DenseMachine.machine x.data) (machine sched x) b B State.preparing where
  live _ _ := rfl
  legal _ _ ok := ⟨h,fun _ => ⟨b,l,ok⟩⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem schedule (d : Data q p) (m : Nat) (l : NextScheduler.bound k q m x.code.size ≤ B) :
    Embeds (sched.program d m x.endpoints x.code) (machine sched x)
      (NextScheduler.bound k q m x.code.size) B (State.evaluating d m) where
  live _ _ := rfl
  legal _ _ ok := ⟨l,fun _ => ok⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem projection : Embeds (RootCopy.cpu q) (machine sched x) B B State.projecting where
  live _ e := e
  legal _ _ ok := ok
  tick _ _ := rfl

def strategic : Schedule k q p (StrategicScheduler.State k q) where
  init ids bits := .fetch (RegionRoot.init ids bits)
  program := StrategicScheduler.machine
  finish v := match v with
    | .done s => some s.mem
    | _ => none

end ATL.Complexity.EvalPipeline
