import ATL.Complexity.SharedCosts

/-! A descending contiguous slice. The first list element occupies
the highest slot. No relation is imposed on the rest of the banks. -/
namespace ATL.Complexity.EndpointSlice
open IndexKernel SparseArena IndexMemory

def atSlot (a : Input) (j : Nat) : Edge := (a.keys j,a.values j)

def putEdge (a : Input) (j : Nat) (e : Edge) : Input :=
  ⟨put a.keys j e.1,put a.values j e.2⟩

theorem read (a : Input) (i j : Nat) (e : Edge) :
    atSlot (putEdge a i e) j = if j = i then e else atSlot a j := by
  by_cases h : j = i <;> simp [atSlot,putEdge,put,h]

def Has (a : Input) (top : Nat) (l : List Edge) :=
  ∀ i (h : i < l.length), atSlot a (top-i) = l[i]

variable {a : Input} {b : Nat} {xs ys : List Edge}

theorem cons {e : Edge} (h : Has a b (e :: xs)) :
    atSlot a b = e ∧ Has a (b-1) xs := by
  constructor
  · exact h 0 (by simp)
  · intro j l
    rw [Nat.sub_sub,Nat.add_comm]
    exact h (j+1) (by simp [l])

theorem append (p : Has a b xs) (q : Has a (b-xs.length) ys) :
    Has a b (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact p i h
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have e := q (i-xs.length) (by omega)
    rw [Nat.sub_sub,show xs.length+(i-xs.length) = i by omega] at e
    exact e

theorem bounded (n : Nat) (l : List Edge) (h : ∀ e ∈ l, e.1 < n ∧ e.2 < n)
    (p : Has a l.length l) :
    EndpointBanks.Holds a (SparseGraph.bounded n l h) := by
  induction l with
  | nil => trivial
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨f,g⟩ := cons p
    simp only [List.length_cons,Nat.add_sub_cancel,atSlot,Prod.mk.injEq] at f g
    simp only [SparseGraph.bounded,List.pmap_cons,EndpointBanks.Holds,List.length_pmap]
    exact ⟨f.1,f.2,ih _ g⟩

end ATL.Complexity.EndpointSlice
