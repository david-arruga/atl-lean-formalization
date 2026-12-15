import ATL.Complexity.TapeView

/-! List-indexed traversals count one tick per cell. In the reverse
direction the list of remaining cells includes its left guard. -/
namespace ATL.Complexity.TapeSweep
open TapeView TickPath

variable {α : Type} {a n : Nat} {M : Machine n a} {p q : Fin n}

def prev (p : Fin n) (l r : Cells a) : Config n a :=
  match l with
  | [] => view p [] r
  | z :: xs => view p xs (z :: r)

theorem back {x y : Symbol a} {l : Cells a} (r : Cells a) (ne : l ≠ [])
    (live : M.answer p = none) (cmd : M.transition p x = ⟨q,y,.left⟩) :
    Path M (view p l (x :: r)) 1 (prev q l (y :: r)) := by
  cases l with
  | nil => contradiction
  | cons => exact left _ _ live cmd

theorem reverse (xs : List α) (f g : α → Symbol a) {l : Cells a} (r : Cells a)
    (ne : l ≠ []) (live : M.answer p = none)
    (cmd : ∀ b, M.transition p (f b) = ⟨p,g b,.left⟩) :
    Path M (prev p (xs.map f ++ l) r) xs.length (prev p l (xs.reverse.map g ++ r)) := by
  induction xs generalizing r with
  | nil => exact .refl _
  | cons b xs ih =>
    have step := back (l := xs.map f ++ l) r (by simp [ne]) live (cmd b)
    have h := join step (ih (g b :: r))
    rw [Nat.add_comm] at h
    simpa only [prev,List.map_cons,List.cons_append,List.length_cons,List.reverse_cons,
      List.map_append,List.append_assoc,List.map_nil,List.nil_append] using h

theorem forward (xs : List α) (f g : α → Symbol a) (l r : Cells a)
    (live : M.answer p = none) (cmd : ∀ b, M.transition p (f b) = ⟨p,g b,.right⟩) :
    Path M (view p l (xs.map f ++ r)) xs.length (view p (xs.reverse.map g ++ l) r) := by
  induction xs generalizing l with
  | nil => exact .refl _
  | cons b xs ih =>
    have h := join (right l (xs.map f ++ r) live (cmd b)) (ih (g b :: l))
    rw [Nat.add_comm] at h
    simpa only [List.map_cons,List.cons_append,List.length_cons,List.reverse_cons,
      List.map_append,List.append_assoc,List.map_nil,List.nil_append] using h

theorem pad (w : Encoding.Word) : tape (raw a w ++ [.blank]) = Machine.initialTape w := by
  rw [← input]
  funext i
  simp only [tape]
  rw [List.getElem?_append]
  split
  · rfl
  split
  · rfl
  · rename_i h
    rw [List.getElem?_eq_none (Nat.le_of_not_gt h)]
    cases i.toNat - (raw a w).length <;> rfl

end ATL.Complexity.TapeSweep
