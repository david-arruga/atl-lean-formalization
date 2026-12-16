import ATL.Complexity.PathEmbedding

/-! Expand X in the scheduler. Other instructions remain macro calls.
The caller receives the updated reference and bit banks directly. -/
namespace ATL.Complexity.NextScheduler
open Encoding EndpointDirectory WordPath PathEmbedding
open Instructions (Op)
variable {k q p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)
  (os : Array (Op k p))

inductive State (k q : Nat) where
  | fetch (s : RegionProgram.State)
  | writing (s : RegionProgram.State) (c : Vector Bool k) (v : EndpointMachine.Reg q)
  | running (s : RegionProgram.State) (z : EndpointWriter.Output) (v : NextCode.Config)
  | done (s : RegionProgram.State)

def writer (c : Vector Bool k) :=
  EndpointMachine.writer d (SparseEval.read c) (fun _ => true) m

def finish : EndpointMachine.Reg q → EndpointWriter.Output
  | .done b c => ⟨b,c.mem⟩
  | _ => ⟨0,u⟩

def launch (s : RegionProgram.State) (z : EndpointWriter.Output) :=
  NextCall.init (NextInterface.memory z s WordRegion.blank WordRegion.zero)

def resume (s : RegionProgram.State) (b : RegionBank.Mem) : RegionProgram.State :=
  ⟨s.row+1,b⟩

def branch (s : RegionProgram.State) (o : Op k p) : State k q :=
  match o with
  | .next c => .writing s c (.load 0 q ⟨u,m⟩)
  | _ => .fetch (resume s (RegionInstruction.step d m u s.row s.mem o))

def tick : State k q → State k q
  | .fetch s =>
    if h : s.row < os.size then branch d m u s os[s.row] else .done s
  | .writing s c v =>
    let w := writer d m c
    if w.halt v then
      let z := finish u v
      .running s z (launch s z)
    else .writing s c (w.tick v)
  | .running s z v =>
    let a := NextInterface.args q m z s
    if (NextCode.cpu a).halt v then .fetch (resume s (NextResult.stack a v.m))
    else .running s z ((NextCode.cpu a).tick v)
  | .done s => .done s

def bound (k q m N : Nat) := N*q+N+8*m+k+1

def legal (B : Nat) : State k q → Prop
  | .fetch s => s.row ≤ os.size ∧ os.size*q+os.size ≤ B ∧
      (s.row < os.size → (RegionProgram.machine d m u os).legal (os.size*q+os.size) s)
  | .writing _ c v => 8*m+k ≤ B ∧
      ((writer d m c).halt v = false → (writer d m c).legal (8*m+k) v)
  | .running s z v =>
    let a := NextInterface.args q m z s
    NextInterface.limit q m os.size ≤ B ∧ s.row < os.size ∧
      ((NextCode.cpu a).halt v = false →
        (NextCode.cpu a).legal (NextInterface.limit q m os.size) v)
  | .done _ => False

def machine : Machine (State k q) :=
  ⟨tick d m u os,legal d m u os,fun v => match v with
    | .done _ => true
    | _ => false⟩

local notation "A" => machine d m u os
local notation "B" => bound k q m os.size

theorem emit (s : RegionProgram.State) (c : Vector Bool k) :
    Embeds (writer d m c) A (8*m+k) (B) (State.writing s c) where
  live _ _ := rfl
  legal _ _ h := ⟨by unfold bound; omega,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem cpu (s : RegionProgram.State) (z : EndpointWriter.Output) (h : s.row < os.size) :
    Embeds (NextCode.cpu (NextInterface.args q m z s)) A
      (NextInterface.limit q m os.size) (B) (State.running s z) where
  live _ _ := rfl
  legal _ _ l := ⟨by unfold bound NextInterface.limit; omega,h,fun _ => l⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.NextScheduler
