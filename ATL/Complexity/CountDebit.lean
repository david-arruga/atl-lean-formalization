import ATL.Complexity.CountRewind

/-! The last active unit is recognizable by the preceding delimiter
or the left blank. This works even for a count of one. -/
namespace ATL.Complexity.CountDebit
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl
open CountRewind

variable (m : Bool)
def returning (d : Nat) : State := if d = 0 then 8 else 7

theorem seek (n : Nat) (l r : Strip) :
    Path (machine m) (view 4 l (units n ++ r)) n (view 4 (units n ++ l) r) := by
  have p := forward (plain n) (fun _ => one) (fun _ => one) l r
    (M := machine m) (p := 4) rfl (by intro; rfl)
  simpa [plain,units,raw,one] using p

theorem turn (k d j : Nat) (g : Word) (r : Strip) :
    Path (machine m)
      (view 4 (units (d+1) ++ CountControl.guard m k) (rest j g ++ r)) 1
      (view 5 (units d ++ CountControl.guard m k) (one :: (rest j g ++ r))) := by
  rw [units_succ,List.cons_append]
  cases j with
  | zero => exact left _ _ rfl rfl
  | succ j =>
    rw [rest,used_succ,List.cons_append,List.cons_append]
    exact left _ _ rfl rfl

theorem reset (k d : Nat) (r : Strip) :
    Path (machine m) (prev 6 (units d ++ CountControl.guard m k) r) 1
      (view (returning d) (units d ++ CountControl.guard m k) r) := by
  cases d with
  | zero =>
    cases m with
    | true => exact right _ _ rfl rfl
    | false =>
      simp only [units,plain,List.replicate_zero,raw,List.map_nil,List.nil_append,
        CountControl.guard,lead,Bool.false_eq_true,if_false,List.map_append,List.map_cons,
        List.reverse_append,List.reverse_singleton,List.cons_append]
      exact right _ _ rfl rfl
  | succ d =>
    rw [units_succ,List.cons_append]
    exact right _ _ rfl rfl

theorem debit (k d j : Nat) (g : Word) (r : Strip) :
    Path (machine m) (view 4 (CountControl.guard m k) (units (d+1) ++ (rest j g ++ r)))
      (d+4) (view (returning d) (units d ++ CountControl.guard m k)
        (rest (j+1) g ++ r)) := by
  have a := join (seek m (d+1) _ _) (turn m k d j g r)
  have p := back (l := units d ++ CountControl.guard m k) (rest j g ++ r)
    (by simp [CountControl.guard]) (M := machine m) (p := 5) (q := 6)
    (x := one) (y := spent) rfl rfl
  rw [show rest (j+1) g ++ r = spent :: (rest j g ++ r) by
    simp only [rest,used_succ,List.cons_append]]
  exact join (u := 1) (join (u := 1) a p) (reset ..)

end ATL.Complexity.CountDebit
