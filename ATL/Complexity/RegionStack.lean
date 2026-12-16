import ATL.Complexity.RegionBank

/-! Live references point strictly below the next free result row.
A pop only changes the stack height. Push overwrites a dead slot. -/
namespace ATL.Complexity.RegionStack
open IndexMemory RegionBank SharedSchedule

def pop (m : Mem) : Mem := {m with top := m.top-1}
def peek {q : Nat} (m : Mem) : Fin q → Bool := get m (m.top-1)

variable {q r : Nat} {m : Mem} {st : Stack q} {v : Vector Bool q}

def Holds (m : Mem) (r : Nat) : Stack q → Prop
  | [] => m.top = 0
  | x :: xs => 0 < m.top ∧ m.ids (m.top-1) < r ∧
      peek m = SparseEval.read x ∧ Holds (pop m) r xs

theorem height (h : Holds m r st) : m.top = st.length := by
  induction st generalizing m with
  | nil => exact h
  | cons x xs ih =>
    rw [Holds] at h
    have e := ih h.2.2.2
    rw [List.length_cons]; simp only [pop] at e; omega

theorem preserve (h : Holds m r st) (u : Mem) (top : u.top = m.top)
    (ids : ∀ j, j < m.top → u.ids j = m.ids j)
    (bits : ∀ j, j < r*q → u.bits j = m.bits j) : Holds u (r+1) st := by
  induction st generalizing m u with
  | nil => rw [Holds,top]; exact h
  | cons x xs ih =>
    rw [Holds] at h ⊢
    have l := ids (m.top-1) (by omega)
    rw [top,l]
    refine ⟨h.1,by omega,?_,ih h.2.2.2 _ (by simp [pop,top]) (fun j hj =>
      ids j (by simp only [pop] at hj; omega)) bits⟩
    rw [← h.2.2.1]
    funext i
    have e := Nat.mul_le_mul_right q h.2.1
    rw [Nat.succ_mul] at e
    simp only [peek,RegionBank.get,top,l,bits _ (by omega : m.ids (m.top-1)*q+i.val < r*q)]

def push (m : Mem) (r : Nat) (f : Fin q → Bool) : Mem :=
  ⟨m.top+1,put m.ids m.top r,(collect r f m.bits).bits⟩

theorem pushed (h : Holds m r st) (f : Fin q → Bool) :
    Holds (push m r f) (r+1) (Vector.ofFn f :: st) := by
  obtain ⟨_,e,o⟩ := path r f m.bits (r+1) (Nat.lt_succ_self _)
  rw [Holds]
  refine ⟨Nat.succ_pos _,by simp [push,put],?_,preserve h _ (by simp [pop,push]) ?_ ?_⟩
  · funext i
    unfold RegionBank.write at e
    simp [peek,RegionBank.get,push,put,e,SparseEval.read]
    cases f i <;> rfl
  · intro j hj
    simp [pop,push,put,Nat.ne_of_lt hj]
  · exact fun j hj => o j (.inl hj)

end ATL.Complexity.RegionStack
