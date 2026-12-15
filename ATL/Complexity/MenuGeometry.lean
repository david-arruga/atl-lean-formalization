import ATL.Complexity.PairMotion

/-! Fresh menu delimiters in absolute coordinates. The left guard
is the next endpoint after the first player's units. -/
namespace ATL.Complexity.MenuGeometry
open Encoding WidthPass CountControl MenuSweep MenuLayout MenuCarry LeftWindow DecisionLink

theorem member {s : Tape 3} {i : Int} {xs : WidthControl.Strip} (h : Has s i xs)
    (j : Int) (lo : i-xs.length < j) (hi : j ≤ i) : s j ∈ xs := by
  induction xs generalizing i with
  | nil => simp at lo; omega
  | cons x xs ih =>
    rw [Has] at h
    rw [List.length_cons] at lo
    by_cases e : j = i
    · simp [e,h.1]
    · exact List.mem_cons_of_mem _ (ih h.2 (by omega) (by omega))

theorem binary {k : Nat} {d : Menus k} {s : Tape 3} {i : Int}
    (h : Has s i (marks (fresh d))) (j : Int) (lo : i-MaskRound.width d < j) (hi : j ≤ i) :
    s j = zero ∨ s j = one := by
  have l := (bound (d := d) (layout d).1).2.2
  have a := member h j (by rw [l]; exact lo) hi
  rw [(layout d).2.2,List.mem_reverse,TapeView.raw,List.mem_map] at a
  obtain ⟨b,_,e⟩ := a
  rw [← e]
  cases b <;> simp [zero,one]

theorem same {s v : Tape 3} {i : Int} {xs : WidthControl.Strip}
    (a : Has s i xs) (b : Has v i xs) (j : Int) (lo : i-xs.length < j) (hi : j ≤ i) :
    s j = v j := by
  induction xs generalizing i with
  | nil => simp at lo; omega
  | cons x xs ih =>
    rw [Has] at a b
    rw [List.length_cons] at lo
    by_cases e : j = i
    · rw [e,a.1,b.1]
    · exact ih a.2 b.2 (by omega) (by omega)

variable {s : Tape 3} {i : Int} {u a : Nat} {ds : Digits}

theorem gap (h : Has s i (marks ((u,a)::ds))) (j : Int)
    (lo : i-(digit u a).length < j) (hi : j < i) (bin : s j = zero ∨ s j = one) :
    s j = one := by
  rw [marks,LeftWindow.append,UnaryAgreement.split,Has] at h
  rw [UnaryAgreement.split,List.length_cons] at lo
  have e := UnaryAgreement.alphabet u a _ (member h.1.2 j (by omega) (by omega))
  rcases e with e | e
  · rcases bin with z | z
    · rw [z] at e; contradiction
    · exact z
  · exact e

theorem length {k : Nat} (d : Menus k) : (fresh d).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fresh,ih]

end ATL.Complexity.MenuGeometry
