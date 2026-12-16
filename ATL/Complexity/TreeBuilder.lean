import ATL.Complexity.TreeStream

/-! Emit directly from the syntax tree. The control stores a stack
of unvisited subtrees and the current operation during its scalar stores. -/
namespace ATL.Complexity.TreeBuilder
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open WordPath TreeStream

inductive State (k p : Nat) where
  | next (b : Image) (os : List (InputFormula k p))
  | store (b : Image) (o : Op k p) (os : List (InputFormula k p)) (v : WordISA.State PrefixStore.PC)
  | copy (b : Image) (os : List (InputFormula k p)) (v : WordISA.State MaskWords.PC)
  | done (b : Image)

def tick : State k p → State k p
  | .next b [] => .done b
  | .next b (f :: os) => .store b (op f) (rest f os) (PrefixStore.start b)
  | .store b o os v =>
    let g := PrefixStore.cpu b o
    if g.halt v then
      let r := PrefixStore.record v b.masks
      match mask o with
      | none => .next r os
      | some c => .copy r os (MaskWords.start c (b.masks b.size))
    else .store b o os (g.tick v)
  | .copy b os v =>
    let g := MaskWords.cpu k
    if g.halt v then .next (PrefixStore.install b v.m.tmp) os
    else .copy b os (g.tick v)
  | z => z

def legal (B : Nat) : State k p → Prop
  | .next b os => b.size+(expand os).length ≤ B ∧ k ≤ B ∧ p ≤ B ∧ 5 ≤ B
  | .store b o _ v =>
    b.size < B ∧ ((PrefixStore.cpu b o).halt v = false → (PrefixStore.cpu b o).legal B v)
  | .copy b _ v => 0 < b.size ∧ b.size ≤ B ∧
      ((MaskWords.cpu k).halt v = false → (MaskWords.cpu k).legal B v)
  | _ => False

def machine (k p : Nat) : Machine (State k p) := ⟨tick,legal,fun z => match z with
  | .done _ => true
  | _ => false⟩

def view : State k p → PrefixBuilder.State k p
  | .next b fs => .next b (expand fs)
  | .store b o fs r => .store b o (expand fs) r
  | .copy b fs r => .copy b (expand fs) r
  | .done b => .done b

theorem tick_eq (z : State k p) : view (tick z) = PrefixBuilder.tick (view z) := by
  cases z with
  | next b fs =>
    cases fs with
    | nil => rfl
    | cons f fs => simp only [view,tick,expose,PrefixBuilder.tick]
  | store b o fs v =>
    simp only [view,tick,PrefixBuilder.tick]
    cases (PrefixStore.cpu b o).halt v <;> cases mask o <;> rfl
  | copy b fs v =>
    simp only [view,tick,PrefixBuilder.tick]
    cases (MaskWords.cpu k).halt v <;> rfl
  | done => rfl

theorem legal_eq (z : State k p) :
    (PrefixBuilder.machine k p).legal B (view z) ↔ (machine k p).legal B z := by
  cases z <;> rfl

theorem halt_eq (z : State k p) :
    (PrefixBuilder.machine k p).halt (view z) = (machine k p).halt z := by
  cases z <;> rfl

end ATL.Complexity.TreeBuilder
