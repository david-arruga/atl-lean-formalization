import ATL.Complexity.RegionInstruction

/-! Indexed instruction fetch and stack updates. A scheduler transition
calls the region operation and copy loop. It is a macro step. -/
namespace ATL.Complexity.RegionProgram
open Encoding EndpointDirectory RegionBank RegionStack WordPath
open Instructions (Op)
open SharedSchedule (Stack)
open RegionInstruction (arity)

variable {q k p : Nat} (d : Data q p) (m : Nat) (u : IndexKernel.Input)

structure State where
  row : Nat
  mem : Mem

def machine (os : Array (Op k p)) : Machine State where
  tick z := if h : z.row < os.size then
      ⟨z.row+1,RegionInstruction.step d m u z.row z.mem os[z.row]⟩
    else z
  legal B z := z.row < os.size ∧ os.size*q+os.size ≤ B ∧ z.mem.top ≤ z.row ∧
    (∀ h : z.row < os.size, arity os[z.row] ≤ z.mem.top) ∧
    ∀ j, j < z.mem.top → z.mem.ids j < z.row
  halt z := z.row == os.size

theorem live {r : Nat} {v : Mem} {st : Stack q} (h : Holds v r st) :
    ∀ j, j < v.top → v.ids j < r := by
  induction st generalizing v with
  | nil => rw [Holds] at h; simp [h]
  | cons x xs ih =>
    rw [Holds] at h
    intro j hj
    by_cases e : j = v.top-1
    · rw [e]; exact h.2.1
    · exact ih h.2.2.2 j (by simp only [pop]; omega)

theorem path (os : Array (Op k p)) (l : List (Op k p)) (r : Nat) (v : Mem)
    (st out : Stack q) (h : Holds v r st) (ht : v.top ≤ r)
    (ok : EndpointSchedule.run d m u l st = some out)
    (ord : ∀ j (hj : j < l.length), os[r+j]? = some l[j])
    (last : r+l.length = os.size) :
    ∃ w, Path (machine d m u os) (os.size*q+os.size) ⟨r,v⟩ l.length ⟨os.size,w⟩ ∧
      Holds w os.size out := by
  induction l generalizing r v st with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at last
    simp only [EndpointSchedule.run,Option.some.injEq] at ok
    subst r; subst out
    exact ⟨v,.refl _,h⟩
  | cons o l ih =>
    rw [List.length_cons] at last
    rw [EndpointSchedule.run,Option.bind_eq_some_iff] at ok
    obtain ⟨next,e,tail⟩ := ok
    obtain ⟨ar,inv⟩ := RegionInstruction.sound d m u o h e
    have lt : r < os.size := by omega
    have eq : os[r] = o := by
      have := ord 0 (by simp)
      simpa [lt] using this
    obtain ⟨w,t,g⟩ := ih (r+1) _ next inv
      (by simp only [RegionInstruction.step,push,RegionInstruction.lower]; omega) tail
      (by intro j hj
          have := ord (j+1) (by simp [hj])
          rwa [List.getElem_cons_succ,← Nat.add_assoc,Nat.add_right_comm] at this) (by omega)
    refine ⟨w,.step ?_ ?_ ?_,g⟩
    · simp [machine,Nat.ne_of_lt lt]
    · refine ⟨lt,Nat.le_refl _,ht,?_,live h⟩
      intro hj; simp only [eq]; exact ar
    · simp only [machine,dif_pos lt,eq]; exact t

end ATL.Complexity.RegionProgram
