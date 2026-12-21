import ATL.Encoding.ArrivalMenuWriter

/-! The row reaches done at the stated time, with no earlier completion.
Even the forward and return motion of the inner scans suffices for the
lower bound. It does not depend on running out the simulation clock. -/
namespace ATL.Encoding.Listed.Forward.MenuControl
open State Tags Slices Wire.Pull.Header
variable {k p : Nat}

def stopped : State → Bool
  | done .. => true
  | _ => false

theorem first (u b : Nat) (r : Part k p) (o : Word) (h : b+entries r.menus ≤ u)
    (n : Nat) : stopped (run n (initial u b r o)) = true ↔ duration u b r ≤ n := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro late
    have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
    have m := menus _ 0 _ r.menus [] (push r.labels.toList o) (Tape.widths u b _ fit)
    rw [List.append_nil] at m
    unfold duration items at late
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (Nat.lt_of_not_ge late))
    dsimp only at m
    rw [e,add] at m
    change run j (run n (initial u b r o)) = _ at m
    cases ex : run n (initial u b r o) <;> rw [ex] at hn m <;> simp [stopped,stable] at hn m
  · intro hn
    rw [bounded u b r o h n hn]
    rfl

theorem pass_lower (xs : List Item) (a i : Nat) :
    Tape.passed xs ≤ Head.time a i xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [Tape.passed,Head.time,Head.forward,List.map_cons,List.sum_cons,
      Tape.stream,List.flatMap_cons,List.length_append,Tape.frame,putHeader_length,
      List.length_nil] at ih ⊢
    rw [Head.price]
    omega

theorem many_lower (xs : List Item) (a i n : Nat) :
    n*Tape.passed xs ≤ work xs a i n := by
  induction n generalizing i with
  | zero => simp [work]
  | succ n ih =>
    have := pass_lower xs a i
    have := ih (i+1)
    rw [work,cost,Nat.succ_mul]
    omega

theorem lower (u b : Nat) (r : Part k p) (h : b+entries r.menus ≤ u) :
    (Tape.render u (build b) r).visits ≤ duration u b r := by
  rw [Tape.render_eq _ _ _ h]
  change choices r.menus * Tape.passed (items u b r) ≤ _
  apply Nat.le_trans _ (Nat.le_succ _)
  rw [time,choices]
  generalize List.finRange k = js
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    apply Nat.add_le_add _ ih
    have := many_lower (items u b r) (0+j.val) 0 (r.menus j).val
    rw [groupTime]
    omega

end ATL.Encoding.Listed.Forward.MenuControl
