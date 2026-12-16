import ATL.Complexity.TreeCost

/-! One external clock covers compilation, a handoff and either a
dense evaluation or a prepared query. The code length comes from
the compiler result. No node count is read by the controller. -/
namespace ATL.Complexity.TreeDriver
open WordPath PathEmbedding SharedTable PrefixImage

inductive Entry where
  | dense (t : MenuBanks.Table)
  | prepared (c : MenuCache.Cache)

structure Data (k q p : Nat) where
  game : Dense k q p
  endpoints : IndexKernel.Input
  ids : IndexMemory.Bank
  bits : IndexMemory.Bank
  output : IndexMemory.Bank

inductive State (k q p : Nat) where
  | building (z : TreeBuilder.State k p)
  | evaluating (b : Image) (v : FetchDriver.State k q)

variable {k q p B l : Nat} (d : Data k q p) (e : Entry)

def input (b : Image) : FetchDriver.Input k q p :=
  ⟨d.game,b,d.endpoints,d.ids,d.bits,d.output⟩

def launch (b : Image) : FetchDriver.State k q :=
  match e with
  | .dense t => FetchDense.start t
  | .prepared c => FetchDriver.enter (input d b) c

def tick : State k q p → State k q p
  | .building (.done b) => .evaluating b (launch d e b)
  | .building z => .building (TreeBuilder.tick z)
  | .evaluating b v => .evaluating b (FetchDriver.tick (input d b) v)

def legal (B : Nat) : State k q p → Prop
  | .building (.done b) => b.size ≤ B
  | .building z => ∃ a ≤ B, TreeBuilder.legal a z
  | .evaluating b v => ∃ a ≤ B, FetchDriver.legal (input d b) a v

def machine : Machine (State k q p) :=
  ⟨tick d e,legal d,fun r => match r with
    | .building _ => false
    | .evaluating b v => (FetchDriver.machine (input d b)).halt v⟩

theorem compiler (h : l ≤ B) :
    Embeds (TreeBuilder.machine k p) (machine d e) l B State.building where
  live _ _ := rfl
  legal z live ok := by cases z <;> first | exact ⟨l,h,ok⟩ | contradiction
  tick z live := by cases z <;> first | rfl | contradiction

theorem evaluation (b : Image) (h : l ≤ B) :
    Embeds (FetchDriver.machine (input d b)) (machine d e) l B (State.evaluating b) where
  live _ h := h
  legal _ _ ok := ⟨l,h,ok⟩
  tick _ _ := rfl

def run (old : Image) (f : InputFormula k p) (clock : Nat) : Option IndexMemory.Bank :=
  match execute (machine d e) clock (.building (TreeCompile.initial old f)) with
  | .evaluating _ (.projecting ⟨.done,_,m⟩) => some m.tmp
  | _ => none

end ATL.Complexity.TreeDriver
