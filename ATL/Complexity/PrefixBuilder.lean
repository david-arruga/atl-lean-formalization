import ATL.Complexity.PrefixAppend

/-! Consume an existing prefix stream. The controller binds the
current constructor and any explicit mask to the two word programs. -/
namespace ATL.Complexity.PrefixBuilder
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open WordPath PathEmbedding

inductive State (k p : Nat) where
  | next (b : Image) (os : List (Op k p))
  | store (b : Image) (o : Op k p) (os : List (Op k p)) (v : WordISA.State PrefixStore.PC)
  | copy (b : Image) (os : List (Op k p)) (v : WordISA.State MaskWords.PC)
  | done (b : Image)

def tick : State k p → State k p
  | .next b [] => .done b
  | .next b (o :: os) => .store b o os (PrefixStore.start b)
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
  | .next b os => b.size+os.length ≤ B ∧ k ≤ B ∧ p ≤ B ∧ 5 ≤ B
  | .store b o _ v =>
    b.size < B ∧ ((PrefixStore.cpu b o).halt v = false → (PrefixStore.cpu b o).legal B v)
  | .copy b _ v => 0 < b.size ∧ b.size ≤ B ∧
      ((MaskWords.cpu k).halt v = false → (MaskWords.cpu k).legal B v)
  | _ => False

def machine (k p : Nat) : Machine (State k p) := ⟨tick,legal,fun z => match z with
  | .done _ => true
  | _ => false⟩

theorem store (b : Image) (o : Op k p) (os : List (Op k p)) (l : b.size < B) :
    Embeds (PrefixStore.cpu b o) (machine k p) B B (State.store b o os) where
  live _ _ := rfl
  legal _ _ h := ⟨l,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

theorem copy (b : Image) (os : List (Op k p)) (l : 0 < b.size) (r : b.size ≤ B) :
    Embeds (MaskWords.cpu k) (machine k p) B B (State.copy b os) where
  live _ _ := rfl
  legal _ _ h := ⟨l,r,fun _ => h⟩
  tick _ e := by simp only [machine,tick,e,Bool.false_eq_true,if_false]

end ATL.Complexity.PrefixBuilder
