import ATL.Encoding.ArrivalMenuRow

/-! Enter after writing the row labels. Finish with the full row,
the same framed cache and the player and width counters. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags Slices Wire.Pull.Header
variable {k p : Nat}

def items (u b : Nat) (r : Part k p) :=
  (mark u (build b) (ActionBits.store r.menus)).1

def duration (u b : Nat) (r : Part k p) := time (items u b r) 0 r.menus + 1

def initial (u b : Nat) (r : Part k p) (o : Word) : State :=
  readMenu (input r.menus) (Tape.stream (items u b r)) (indexWidth u) 0 0
    (push r.labels.toList o)

theorem row (u b : Nat) (r : Part k p) (o : Word) (h : b+entries r.menus ≤ u) :
    run (duration u b r) (initial u b r o) =
      done (Tape.stream (items u b r)) (indexWidth u) k
        (push (Tape.render u (build b) r).block.out.bits o) := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have m := menus _ 0 _ r.menus [] (push r.labels.toList o) (Tape.widths u b _ fit)
  rw [List.append_nil,Nat.zero_add,exact_bits] at m
  rw [duration,initial,items,add,m,Tape.render_eq _ _ _ h]
  simp only [Tags.render,push_append]
  rfl

theorem limit (u b : Nat) (r : Part k p) (h : b+entries r.menus ≤ u) :
    duration u b r ≤ 17*(Tape.render u (build b) r).visits + 1 := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have ne : items u b r ≠ [] := by
    intro e
    have l := (Tape.metrics u b _ fit).1
    unfold items at e
    rw [e,List.length_nil,Tags.count] at l
    have := entries_pos r.menus
    omega
  rw [duration,Tape.render_eq _ _ _ h]
  have z := total _ 0 r.menus ne
  rw [Nat.mul_left_comm _ 17] at z
  exact Nat.add_le_add_right z _

theorem stable (n : Nat) (c : Word) (w a : Nat) (o : Word) :
    run n (done c w a o) = done c w a o := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem bounded (u b : Nat) (r : Part k p) (o : Word) (h : b+entries r.menus ≤ u)
    (n : Nat) (t : duration u b r ≤ n) :
    run n (initial u b r o) =
      done (Tape.stream (items u b r)) (indexWidth u) k
        (push (Tape.render u (build b) r).block.out.bits o) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [add,row _ _ _ _ h,stable]

end ATL.Encoding.Listed.Forward.MenuControl
