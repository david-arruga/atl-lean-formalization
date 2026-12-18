import ATL.Complexity.ExactCommit

/-! A left sweep resolves the pending column and stops at the blank
before the two auxiliary cells. Both auxiliary cells are preserved. -/
namespace ATL.Complexity.ExactReturn
open ExactControl ExactLayout TickPath TapeView TapeSweep

def start (q : Q) (w : Strip21) :=
  view q [.input false,.input true,.blank] (w ++ [.blank])
def stop (q : Q) (w : Strip21) :=
  view q (w.reverse ++ [.input false,.input true,.blank]) [.blank]

theorem back (b : Bool) (w r : Strip21) (ok : .blank ∉ w.map (commit b)) :
    Path machine (prev (ret b) (w ++ [.input false,.input true,.blank]) r)
      w.length (view (ret b) [.input true,.blank] (.input false :: ((w.reverse.map (commit b)) ++ r))) := by
  induction w generalizing r with
  | nil => exact .refl _
  | cons x w ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ok
    have ne : x ≠ .blank := by intro e; subst x; exact ok.1 rfl
    have a := TapeSweep.back (l := w ++ [.input false,.input true,.blank]) r (by simp)
      (M := machine) (p := ret b) (q := ret b) (x := x) (y := commit b x)
      (by cases b <;> rfl) (by cases x with
        | blank => contradiction
        | _ => cases b <;> rfl)
    have t := join a (ih (commit b x :: r) ok.2)
    rw [Nat.add_comm] at t
    simpa only [prev,List.cons_append,List.length_cons,List.reverse_cons,List.map_append,
      List.map_cons,List.map_nil,List.append_assoc,List.singleton_append,List.nil_append] using t

theorem home (b : Bool) (w : Strip21) (ok : .blank ∉ w.map (commit b)) :
    Path machine (prev (ret b) (w.reverse ++ [.input false,.input true,.blank]) [.blank])
      (w.length+5) (start 16 (w.map (commit b))) := by
  have t := back b w.reverse [.blank] (by rwa [List.map_reverse,List.mem_reverse])
  rw [List.reverse_reverse,List.length_reverse] at t
  let r := w.map (commit b) ++ [.blank]
  have z : Path machine (view (ret b) [.input true,.blank] (.input false :: r)) 5
      (view 16 [.input false,.input true,.blank] r) := by
    cases b <;>
      exact join (join (join (join (left _ _ rfl rfl) (left _ _ rfl rfl))
        (right _ _ rfl rfl)) (right _ _ rfl rfl)) (right _ _ rfl rfl)
  exact join t z

theorem rewind (b : Bool) (w : Strip21) (ok : .blank ∉ w.map (commit b)) :
    Path machine (stop (scan b 0) w) (w.length+6) (start 16 (w.map (commit b))) := by
  rw [show w.length+6 = 1+(w.length+5) by omega]
  exact join (TapeSweep.back [] (by simp) (by cases b <;> rfl) (by cases b <;> rfl)) (home b w ok)

end ATL.Complexity.ExactReturn
