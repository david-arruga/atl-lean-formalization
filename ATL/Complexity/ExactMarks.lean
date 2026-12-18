import ATL.Complexity.ExactLayout

/-! Recover the indexed tape as a list with the first bit of each
constructor tagged. The other bits retain their original symbols. -/
namespace ATL.Complexity.ExactMarks
open Encoding Instructions ExactControl ExactLayout OpPositions BitTrack
variable {k p : Nat}

def paint (m : Marks) (i : Nat) (w : Word) : Strip21 :=
  w.mapIdx fun j b => pack (m (i+j : Nat)) (.input b)

theorem cat (m : Marks) (i : Nat) (u w : Word) :
    paint m i (u ++ w) = paint m i u ++ paint m (i+u.length) w := by
  simp only [paint,List.mapIdx_append,Nat.add_assoc,Nat.add_comm u.length]

theorem plain (m : Marks) (i : Nat) (w : Word)
    (h : ∀ j, i ≤ j → j < i+w.length → m j = false) :
    paint m i w = TapeView.raw 21 w := by
  apply List.ext_getElem
  · simp [paint,TapeView.raw]
  intro j hj _
  simp only [paint,List.length_mapIdx] at hj
  have e := h (i+j) (by omega) (by omega)
  rw [Int.natCast_add] at e
  simp [paint,TapeView.raw,e,pack,GapTape.visible]

theorem first (h : Fin k → Bool) (o : Op k p) (m : Marks) (i : Nat)
    (yes : m i = true) (no : ∀ j, i < j → j < i+(put o []).length → m j = false) :
    paint m i (put o []) = token (field h [] (List.finRange k)) o := by
  have one (b : Bool) (w : Word) (e : put o [] = b :: w) :
      paint m i (put o []) = tag b :: TapeView.raw 21 w := by
    rw [e] at no ⊢
    rw [← List.singleton_append,cat,plain m _ w]
    · simp [paint,yes,tag]
    · intro j a l
      simp only [List.length_cons,List.length_nil] at *
      exact no j (by omega) (by omega)
  cases o <;> rw [one _ _ rfl] <;> simp only [token,vector,List.append_nil] <;> rfl

theorem stream (h : Fin k → Bool) (ops : List (Op k p)) (m : Marks) (i : Nat)
    (ok : ∀ j : Nat, i ≤ j → (m j = true ↔ j ∈ starts i ops)) :
    paint m i (bits ops) = ops.flatMap (token (field h [] (List.finRange k))) := by
  induction ops generalizing i with
  | nil => rfl
  | cons o os ih =>
    simp only [starts,List.mem_cons] at ok
    have low := (ordered (i+(put o []).length) os).2
    have := width o
    change paint m i (put o (bits os)) = _
    rw [OpPositions.append,cat,List.flatMap_cons,first h o m i ((ok i (by omega)).mpr (.inl rfl))]
    · rw [ih]
      intro j hj
      rw [ok j (by omega),or_iff_right (by omega)]
    · intro j hj lt
      apply Bool.eq_false_iff.mpr
      intro hx
      rcases (ok j (by omega)).mp hx with eq | mem
      · omega
      · exact Nat.not_le_of_lt lt (low j mem).1

end ATL.Complexity.ExactMarks
