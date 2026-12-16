import ATL.Complexity.LabelConvert
import ATL.Complexity.LabelAnswer

/-! A single external clock covers label conversion, handoff and a tree run. -/
namespace ATL.Complexity.LabelBoot
open WordPath PathEmbedding SharedTable PrefixImage
open IndexMemory (Bank)
open TreeDriver (Data Entry)

inductive State (k q p : Nat) where
  | converting (v : LabelPack.State q)
  | running (labels : Bank) (z : LabelTree.State k q p)

variable {k q p l B : Nat} (d : Data k q p) (e : Entry) (old : Image) (f : InputFormula k p)

def data (labels : Bank) : LabelTree.Data k q p :=
  ⟨labels,d.game,d.endpoints,d.ids,d.bits,d.output⟩

def tick : State k q p → State k q p
  | .converting (.done _ b) => .running b (.building (TreeCompile.initial old f))
  | .converting v => .converting (LabelPack.tick d.game.labels v)
  | .running b z => .running b (LabelTree.tick (data d b) e z)

def legal (B : Nat) : State k q p → Prop
  | .converting (.done j _) => j ≤ B
  | .converting v => ∃ a ≤ B, LabelPack.legal p a v
  | .running b z => ∃ a ≤ B, LabelTree.legal (data d b) a z

def machine : Machine (State k q p) :=
  ⟨tick d e old f,legal d,fun r => match r with
    | .converting _ => false
    | .running b z => (LabelTree.machine (data d b) e).halt z⟩

theorem conversion (h : l ≤ B) :
    Embeds (LabelPack.machine d.game.labels) (machine d e old f) l B State.converting where
  live _ _ := rfl
  legal z live ok := by cases z <;> first | exact ⟨l,h,ok⟩ | contradiction
  tick z live := by cases z <;> first | rfl | contradiction

theorem evaluation (b : Bank) (h : l ≤ B) :
    Embeds (LabelTree.machine (data d b) e) (machine d e old f) l B (State.running b) where
  live _ h := h
  legal _ _ ok := ⟨l,h,ok⟩
  tick _ _ := rfl

def run (scratch : Bank) (clock : Nat) : Option Bank :=
  match execute (machine d e old f) clock (.converting (.load 0 0 scratch)) with
  | .running _ (.evaluating _ (.projecting ⟨.done,_,m⟩)) => some m.tmp
  | _ => none

end ATL.Complexity.LabelBoot
