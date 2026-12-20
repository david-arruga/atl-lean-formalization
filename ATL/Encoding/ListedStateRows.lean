import ATL.Encoding.ListedRequestRow

namespace ATL.Encoding.Listed.Wire.Pull.StateWork
open Schedule
variable {k p q : Nat}

/-- Sum the second projection of the intersections used by Path.evaluate. -/
def work (read : Read k p q) : List Path.Spine → Nat
  | [] => 0
  | j :: js =>
    let t := Path.walk .cursor read (List.finRange k) j
    (StateDigits.intersection t.1.1.1).2 + work read js

theorem emit_bound (read : Read k p q) (js : List Path.Spine) :
    work read js ≤ (Path.emit .cursor read js).1.1.inspections * (3*indexWidth q) := by
  induction js with
  | nil => exact Nat.zero_le _
  | cons j js ih =>
    let t := Path.walk .cursor read (List.finRange k) j
    have h := StateDigits.charged t.1.1.1
    have a := Nat.le_trans h (Nat.mul_le_mul_right (3*indexWidth q)
      (Nat.le_add_left _ t.1.1.2))
    simp only [work,Path.emit,Path.evaluate,StateDigits.intersection_eq]
    split <;> simp only [Nat.add_mul] <;> exact Nat.add_le_add
      (by simpa only [Nat.add_mul] using a) ih

def row (read : Read k p q) := work read (Radix.prepare read).product.items

theorem row_bound (first : Fin k) (read : Read k p q) :
    row read ≤ (runRow first read).1.1.inspections * (3*indexWidth q) :=
  emit_bound read _

theorem model_bound (first : Fin k) (r : Row k p q) (tag : Fin k → Log) :
    row (model r tag) ≤ r.run.inspections * (3*indexWidth q) := by
  have h := row_bound first (model r tag)
  rw [run_eq,r.prepared_eq] at h
  exact h

def source (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :=
  x.total fun s => row (model (x.rows s) (tags s))

theorem source_bound (x : Source) (tags : Fin x.states.val → Fin x.players.val → Log) :
    source x tags ≤ x.inspections * (3*indexWidth x.states.val) := by
  unfold source Source.total Source.inspections Source.reports
  generalize List.finRange x.states.val = ss
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (model_bound ⟨0,x.players.property⟩ _ _) ih

end ATL.Encoding.Listed.Wire.Pull.StateWork
