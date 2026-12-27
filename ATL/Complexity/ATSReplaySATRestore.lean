import ATL.Complexity.ATSReplaySATValidate

/-! Restore the consumed prefixes. The time depends on how far
the individual scan advanced, even on a very long certificate. -/
namespace ATL.Complexity.ATSReplaySAT
open Encoding ATSStack

def work (s : Q) (w r d z h k u : Word) : S := cfg s [] w r d z h k u

def home (s : Q) (w d z : Word) : S := work s w [] d z [] [] []

theorem restore_book (i : Slot) (ok : Bool) (w r d z : Word) :
    path (work (.restoreBook i ok) w r d z [] [] []) (r.length+1)
      (home (nextLit i ok) w (r.reverse ++ d) z) := by
  induction r generalizing d with
  | nil => exact single rfl (by intro j; cases j <;> rfl)
  | cons b r ih =>
    have p : path (work (.restoreBook i ok) w (b :: r) d z [] [] []) 1
        (work (.restoreBook i ok) w r (b :: d) z [] [] []) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (p.trans (ih (b :: d))).mono (by simp only [List.length_cons]; omega)

theorem restore_cert (i : Slot) (ok : Bool) (w r d z h : Word) :
    path (work (.restoreCert i ok) w r d z h [] []) (h.length+r.length+2)
      (home (nextLit i ok) w (r.reverse ++ d) (h.reverse ++ z)) := by
  induction h generalizing z with
  | nil =>
    have p : path (work (.restoreCert i ok) w r d z [] [] []) 1
        (work (.restoreBook i ok) w r d z [] [] []) :=
      single rfl (by intro j; cases j <;> rfl)
    exact (p.trans (restore_book i ok w r d z)).mono (by simp only [List.length_nil]; omega)
  | cons b h ih =>
    have p : path (work (.restoreCert i ok) w r d z (b :: h) [] []) 1
        (work (.restoreCert i ok) w r d (b :: z) h [] []) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (p.trans (ih (b :: z))).mono (by simp only [List.length_cons]; omega)

theorem drain (i : Slot) (ok : Bool) (w r d z h u : Word) :
    path (work (.drain i ok) w r d z h [] u) (u.length+h.length+r.length+3)
      (home (nextLit i ok) w (r.reverse ++ d) (h.reverse ++ z)) := by
  induction u with
  | nil =>
    have p : path (work (.drain i ok) w r d z h [] []) 1
        (work (.restoreCert i ok) w r d z h [] []) :=
      single rfl (by intro j; cases j <;> rfl)
    exact (p.trans (restore_cert i ok w r d z h)).mono (by simp only [List.length_nil]; omega)
  | cons b u ih =>
    have p : path (work (.drain i ok) w r d z h [] (b :: u)) 1
        (work (.drain i ok) w r d z h [] u) :=
      single rfl (by intro j; cases j <;> rfl)
    exact (p.trans ih).mono (by simp only [List.length_cons]; omega)

theorem reset (l : Label) (w r d z h k u : Word) :
    path (work (.reset l) w r d z h k u) (u.length+1)
      (work (.compareTag l true) w r d z h (u.reverse ++ k) []) := by
  induction u generalizing k with
  | nil => exact single rfl (by intro j; cases j <;> rfl)
  | cons b u ih =>
    have p : path (work (.reset l) w r d z h k (b :: u)) 1
        (work (.reset l) w r d z h (b :: k) u) :=
      single rfl (by intro j; cases j <;> rfl)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact (p.trans (ih (b :: k))).mono (by simp only [List.length_cons]; omega)

end ATL.Complexity.ATSReplaySAT
