import ATL.Complexity.EndpointSlice

/-! Interleaving two descending streams preserves all earlier writes,
including those in the lower half. Zero is never a live address. -/
namespace ATL.Complexity.EndpointPair
open EndpointSlice SparseArena IndexKernel

structure Cursor where
  mem : Input
  left : Nat

def push (m : Nat) (c : Cursor) (e f : Edge) : Cursor :=
  ⟨putEdge (putEdge c.mem (m+c.left) e) c.left f,c.left-1⟩

def fill (m : Nat) (c : Cursor) : List Edge → List Edge → Cursor
  | e :: es, f :: fs => fill m (push m c e f) es fs
  | _, _ => c

theorem chain (m : Nat) (c : Cursor) (es fs us vs : List Edge)
    (h : es.length = fs.length) :
    fill m c (es ++ us) (fs ++ vs) = fill m (fill m c es fs) us vs := by
  induction es generalizing fs c <;> cases fs <;> simp_all [fill]

theorem prepend {a : Input} {b : Nat} {e : Edge} {es : List Edge}
    (h : atSlot a b = e) (l : Has a (b-1) es) : Has a b (e :: es) := by
  intro i hi
  cases i with
  | zero => exact h
  | succ i =>
    rw [List.getElem_cons_succ,Nat.add_comm,Nat.sub_add_eq]
    exact l i (by simpa using hi)

def Protected (m r j : Nat) := j = 0 ∨ m+r < j ∨ r < j ∧ j ≤ m

theorem slices (m : Nat) (c : Cursor) (es fs : List Edge)
    (eq : es.length = fs.length) (cap : es.length ≤ c.left) (top : c.left ≤ m) :
    let d := fill m c es fs
    d.left = c.left-es.length ∧ Has d.mem (m+c.left) es ∧ Has d.mem c.left fs ∧
    ∀ j, Protected m c.left j → atSlot d.mem j = atSlot c.mem j := by
  induction es generalizing c fs with
  | nil =>
    cases fs <;> simp_all [Has,fill]
  | cons e es ih =>
    cases fs with
    | nil => simp at eq
    | cons f fs =>
      simp only [List.length_cons] at cap eq
      rw [fill]
      dsimp only
      obtain ⟨r,h,l,p⟩ := ih (push m c e f) fs (by omega)
        (by simp only [push]; omega) (by simp only [push]; omega)
      simp only [push] at r h l p ⊢
      refine ⟨by rw [r,List.length_cons]; omega,prepend ?_ ?_,prepend ?_ l,?_⟩
      · rw [p _ (by unfold Protected; omega),read,if_neg (by omega),read,if_pos rfl]
      · rwa [show m+c.left-1 = m+(c.left-1) by omega]
      · rw [p _ (by unfold Protected; omega),read,if_pos rfl]
      · intro j hj
        unfold Protected at hj
        rw [p _ (by unfold Protected; omega),read,if_neg (by omega),read,if_neg (by omega)]

theorem full (a : Input) (m : Nat) (es fs : List Edge)
    (e : es.length = m) (f : fs.length = m) :
    Has (fill m ⟨a,m⟩ es fs).mem (es ++ fs).length (es ++ fs) := by
  obtain ⟨_,u,v,_⟩ := slices m ⟨a,m⟩ es fs (e.trans f.symm) (Nat.le_of_eq e) (Nat.le_refl _)
  rw [List.length_append,e,f]
  apply append u
  rwa [e,Nat.add_sub_cancel]

end ATL.Complexity.EndpointPair
