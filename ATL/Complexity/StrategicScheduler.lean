import ATL.Complexity.StrategicJob
import ATL.Complexity.BooleanDispatch

/-! All strategic instructions use a writer followed by the selected
word program. Atom and Boolean instructions run a separate word program. -/
namespace ATL.Complexity.StrategicScheduler
open Encoding EndpointDirectory WordPath PathEmbedding StrategicJob
open Instructions (Op)
variable {k q p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)
  (os : Array (Op k p))

inductive State (k q : Nat) where
  | fetch (s : RegionProgram.State)
  | writing (s : RegionProgram.State) (c : Vector Bool k) (mode : Mode) (v : EndpointMachine.Reg q)
  | running (s : RegionProgram.State) (z : EndpointWriter.Output) (mode : Mode)
      (v : StrategicJob.State mode)
  | point (s : RegionProgram.State) (kind : BooleanCode.Kind) (v : WordISA.State BooleanCode.PC)
  | done (s : RegionProgram.State)

def writer (s : RegionProgram.State) (c : Vector Bool k) (mode : Mode) :=
  EndpointMachine.writer d (SparseEval.read c) (guard q s mode) m

def dispatch (s : RegionProgram.State) (o : Op k p) : State k q :=
  match o with
  | .next c => .writing s c none (.load 0 q ⟨u,m⟩)
  | .always c => .writing s c (some true) (.load 0 q ⟨u,m⟩)
  | .until c => .writing s c (some false) (.load 0 q ⟨u,m⟩)
  | _ => .point s (BooleanDispatch.kind o) (BooleanReturn.start (BooleanDispatch.memory d s o))

def tick : State k q → State k q
  | .fetch s =>
    if h : s.row < os.size then dispatch d m u s os[s.row] else .done s
  | .writing s c mode v =>
    let w := writer d m s c mode
    if w.halt v then
      let z := NextScheduler.finish u v
      .running s z mode (start s z mode)
    else .writing s c mode (w.tick v)
  | .running s z mode v =>
    let a := cpu q m s z mode
    if a.halt v then .fetch (NextScheduler.resume s (output q m s z mode v))
    else .running s z mode (a.tick v)
  | .point s kind v =>
    let b := BooleanCode.cpu (BooleanDispatch.args q s) kind
    if b.halt v then .fetch (NextScheduler.resume s (BooleanReturn.output v))
    else .point s kind (b.tick v)
  | .done s => .done s

def legal (B : Nat) : State k q → Prop
  | .fetch s => s.row ≤ os.size ∧ os.size*q+os.size ≤ B ∧
      (s.row < os.size → (RegionProgram.machine d m u os).legal (os.size*q+os.size) s)
  | .writing s c mode v => 8*m+k ≤ B ∧
      ((writer d m s c mode).halt v = false → (writer d m s c mode).legal (8*m+k) v)
  | .running s z mode v =>
    let a := cpu q m s z mode
    limit q m os.size mode ≤ B ∧ s.row < os.size ∧
      (a.halt v = false → a.legal (limit q m os.size mode) v)
  | .point s kind v =>
    let b := BooleanCode.cpu (BooleanDispatch.args q s) kind
    BooleanDispatch.limit q os.size ≤ B ∧ s.row < os.size ∧
      (b.halt v = false → b.legal (BooleanDispatch.limit q os.size) v)
  | .done _ => False

def machine : Machine (State k q) :=
  ⟨tick d m u os,legal d m u os,fun v => match v with
    | .done _ => true
    | _ => false⟩

local notation "A" => machine d m u os
local notation "B" => NextScheduler.bound k q m os.size

theorem emit (s : RegionProgram.State) (c : Vector Bool k) (mode : Mode) :
    Embeds (writer d m s c mode) A (8*m+k) (B) (State.writing s c mode) where
  live _ _ := rfl
  legal _ _ h := ⟨by unfold NextScheduler.bound; omega,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem call (s : RegionProgram.State) (z : EndpointWriter.Output) (mode : Mode)
    (h : s.row < os.size) :
    Embeds (cpu q m s z mode) A (limit q m os.size mode) (B) (State.running s z mode) where
  live _ _ := rfl
  legal _ _ l := ⟨fits _ _ _ _ _,h,fun _ => l⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem point (s : RegionProgram.State) (kind : BooleanCode.Kind) (h : s.row < os.size) :
    Embeds (BooleanCode.cpu (BooleanDispatch.args q s) kind) A (BooleanDispatch.limit q os.size)
      (B) (State.point s kind) where
  live _ _ := rfl
  legal _ _ l := ⟨by unfold BooleanDispatch.limit NextScheduler.bound; omega,h,fun _ => l⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.StrategicScheduler
