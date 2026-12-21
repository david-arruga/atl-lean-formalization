import ATL.Encoding.ArrivalMeasureTriangle

/-! A lower bound for this particular control. Every proposal scans all
records. The unit-cost profile count alone misses the lengths of those records. -/
namespace ATL.Encoding.Listed.Forward.Measure
open Slices Wire.Pull.Header

theorem visits (x : GameInput) : (report x).visits ≤ Engine.time x := by
  have a := (MenuControl.sandwich (Prime.total x) x.states.val (parts x) (Nat.le_refl _)).1
  have b := Feed.lower (indexWidth x.states.val) (Prime.total x) x.states.val (parts x)
  unfold report Engine.time Engine.through Feed.time
  unfold Prime.total at *
  omega

theorem row (r : Part 1 p) (u b : Nat) (h : b+entries r.menus ≤ u) :
    (r.menus 0).val^3 ≤ (Tape.render u (build b) r).visits := by
  have fit : b+(ActionBits.store r.menus).length ≤ u := by rw [Tags.count]; exact h
  have cost := (Tape.metrics u b _ fit).2.2
  rw [Tape.render_eq _ _ _ h]
  dsimp only
  have e : choices r.menus = (r.menus 0).val := by simp [choices,List.finRange_succ]
  rw [cost,e,Nat.pow_succ _ 2,Nat.mul_comm (_^2)]
  apply Nat.mul_le_mul_left
  have f := payload r.menus
  rw [Nat.mul_succ] at f
  rw [Nat.pow_two]
  omega

theorem sharp (n : Nat) : (n+1)^3 ≤ Engine.time (one n) := by
  apply Nat.le_trans _ (visits _)
  let r := strip ((one n).rows (0 : Fin 1))
  have h : 1+entries r.menus ≤ Prime.total (one n) := by
    rw [Prime.total,capacity_eq,states,count]
    change 1+1*(n+1) ≤ 1+(n+1)
    omega
  have a := row r _ _ h
  have e : parts (one n) = [r] := by
    unfold parts
    change (List.finRange 1).map _ = _
    rw [List.finRange_succ]
    rfl
  rw [report,e,Tape.directory,Tape.directory]
  exact Nat.le_trans a (Nat.le_add_right ..)

end ATL.Encoding.Listed.Forward.Measure
