import ATL.Complexity.ExactInput

/-! Composition rules for a pass that moves right one cell per tick. -/
namespace ATL.Complexity.ExactSweep
open ExactControl TapeView TickPath
variable {p q z : Q} {u v w t : Strip21} {x y : C}

def Go (p : Q) (u v : Strip21) (q : Q) :=
  ∀ l r : Strip21, Path machine (view p l (u ++ r)) u.length (view q (v.reverse ++ l) r)

theorem nil (p : Q) : Go p [] [] p := fun _ _ => .refl _

theorem cons (live : machine.answer p = none) (cmd : machine.transition p x = ⟨q,y,.right⟩)
    (tail : Go q u v z) : Go p (x :: u) (y :: v) z := by
  intro l r
  have a := join (right l (u ++ r) live cmd) (tail (y :: l) r)
  rw [Nat.add_comm] at a
  simpa only [List.cons_append,List.length_cons,List.reverse_cons,List.append_assoc,
    List.nil_append] using a

theorem append (a : Go p u v q) (b : Go q w t z) : Go p (u ++ w) (v ++ t) z := by
  intro l r
  rw [List.append_assoc,List.length_append,List.reverse_append,List.append_assoc]
  exact join (a l (w ++ r)) (b _ r)

theorem rawGo (seen : Bool) (w : Encoding.Word) :
    Go (scan seen 0) (raw 21 w) (raw 21 w) (scan seen 0) := by
  induction w with
  | nil => exact nil _
  | cons b w ih =>
    apply cons _ _ ih <;> cases b <;> cases seen <;> rfl

theorem skip {α : Type} (f : α → C) (xs : List α)
    (live : machine.answer p = none) (cmd : ∀ a, machine.transition p (f a) = ⟨p,f a,.right⟩) :
    Go p (xs.map f) (xs.map f) p := by
  induction xs with
  | nil => exact nil _
  | cons a xs ih => exact cons live (cmd a) ih

end ATL.Complexity.ExactSweep
