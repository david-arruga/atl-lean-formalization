import ATL.Complexity.PrefixStore

namespace ATL.Complexity.PrefixAppend
open Encoding PrefixImage IndexMemory
open Instructions (Op)
variable {k p B : Nat}
open PrefixStore

def Same (b d : Image) (j : Nat) :=
  b.tags j = d.tags j ∧ b.data j = d.data j ∧ b.masks j = d.masks j

theorem unchanged (b : Image) (o : Op k p) (j : Nat) (ne : j ≠ b.size) :
    Same (push b o) b j := by
  unfold PrefixStore.push
  cases mask o <;> simp [Same,install,record,finish,memory,put,ne]

theorem tail (b : Image) (o : Op k p) (i : Nat) (l : k ≤ i) :
    (push b o).masks b.size i = b.masks b.size i := by
  unfold PrefixStore.push
  cases mask o <;> simp [install,record,finish,MaskWords.overlay,Nat.not_lt_of_le l]

theorem current (b : Image) (o : Op k p) : Cell (push b o) b.size o := by
  unfold PrefixStore.push
  cases h : mask o with
  | none => simp [Cell,h,record,finish,memory,put]
  | some c =>
    simp [Cell,h,install,record,finish,memory,put,MaskWords.overlay,MaskWords.source]

def emit (b : Image) : List (Op k p) → Image
  | [] => b
  | o :: os => emit (push b o) os

theorem length (b : Image) (os : List (Op k p)) :
    (emit b os).size = b.size+os.length := by
  induction os generalizing b with
  | nil => rfl
  | cons o os ih => rw [emit,ih,size,List.length_cons]; omega

theorem outside (b : Image) (os : List (Op k p)) (j : Nat)
    (l : j < b.size ∨ b.size+os.length ≤ j) : Same (emit b os) b j := by
  induction os generalizing b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons o os ih =>
    rw [List.length_cons] at l
    obtain ⟨a,d,e⟩ := unchanged b o j (by omega)
    obtain ⟨x,y,z⟩ := ih (push b o) (by rw [size]; omega)
    exact ⟨x.trans a,y.trans d,z.trans e⟩

theorem live (b : Image) (os : List (Op k p)) (j : Nat) (l : j < os.length) :
    Cell (emit b os) (b.size+j) os[j] := by
  induction os generalizing b j with
  | nil => contradiction
  | cons o os ih =>
    cases j with
    | zero =>
      obtain ⟨a,d,e⟩ := outside (push b o) os b.size (by rw [size]; omega)
      simp only [emit,Cell,Nat.add_zero,List.getElem_cons_zero,a,d,e]
      exact current b o
    | succ j =>
      have t := ih (push b o) j (by simpa using l)
      rw [size,show b.size+1+j = b.size+(j+1) by omega] at t
      exact t

end ATL.Complexity.PrefixAppend
