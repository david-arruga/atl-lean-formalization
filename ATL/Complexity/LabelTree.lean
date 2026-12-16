import ATL.Complexity.LabelQuery

/-! A syntax-tree interface to the flat label program. The label
bank is already available on entry. -/
namespace ATL.Complexity.LabelTree
open WordPath PathEmbedding SharedTable PrefixImage
open TreeDriver (Entry)

structure Data (k q p : Nat) where
  labels : IndexMemory.Bank
  game : Dense k q p
  endpoints : IndexKernel.Input
  ids : IndexMemory.Bank
  bits : IndexMemory.Bank
  output : IndexMemory.Bank

inductive State (k q p : Nat) where
  | building (z : TreeBuilder.State k p)
  | evaluating (b : Image) (v : LabelDriver.State k q)

variable {k q p B l : Nat} (d : Data k q p) (e : Entry)

def input (b : Image) : LabelDriver.Input k q p :=
  ⟨d.labels,d.game,b,d.endpoints,d.ids,d.bits,d.output⟩

def launch (b : Image) : LabelDriver.State k q :=
  match e with
  | .dense t => .preparing (.load 0 0 t)
  | .prepared c => LabelDriver.enter (input d b) c

def tick : State k q p → State k q p
  | .building (.done b) => .evaluating b (launch d e b)
  | .building z => .building (TreeBuilder.tick z)
  | .evaluating b v => .evaluating b (LabelDriver.tick (input d b) v)

def legal (B : Nat) : State k q p → Prop
  | .building (.done b) => b.size ≤ B
  | .building z => ∃ a ≤ B, TreeBuilder.legal a z
  | .evaluating b v => ∃ a ≤ B, LabelDriver.legal (input d b) a v

def machine : Machine (State k q p) :=
  ⟨tick d e,legal d,fun r => match r with
    | .building _ => false
    | .evaluating b v => (LabelDriver.machine (input d b)).halt v⟩

theorem compiler (h : l ≤ B) :
    Embeds (TreeBuilder.machine k p) (machine d e) l B State.building where
  live _ _ := rfl
  legal z live ok := by cases z <;> first | exact ⟨l,h,ok⟩ | contradiction
  tick z live := by cases z <;> first | rfl | contradiction

theorem evaluation (b : Image) (h : l ≤ B) :
    Embeds (LabelDriver.machine (input d b)) (machine d e) l B (State.evaluating b) where
  live _ h := h
  legal _ _ ok := ⟨l,h,ok⟩
  tick _ _ := rfl

def run (old : Image) (f : InputFormula k p) (clock : Nat) : Option IndexMemory.Bank :=
  match execute (machine d e) clock (.building (TreeCompile.initial old f)) with
  | .evaluating _ (.projecting ⟨.done,_,m⟩) => some m.tmp
  | _ => none

end ATL.Complexity.LabelTree
