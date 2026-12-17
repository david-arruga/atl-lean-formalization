import ATL.Complexity.SATProfileStep

/-! A constant-size control erases leading ones provisionally.
Finding a zero restores them up to the nearest separator. Passing a
separator commits the reset of a full field. -/
namespace ATL.Complexity.SATProfileCarry
open SATProfileStrip TapeView TapeSweep TickPath

def ret (b : Bool) : Fin 7 := if b then 3 else 4
def halt (b : Bool) : Fin 7 := if b then 5 else 6

def machine : Machine 7 1 where
  start := 0
  answer q := if q.val < 5 then none else some (q == 5)
  transition q z := match q.val,z with
    | 0,_ => ⟨1,z,.right⟩
    | 1,.work _ => ⟨1,z,.right⟩
    | 1,.input true => ⟨1,.input false,.right⟩
    | 1,.input false => ⟨2,.input true,.left⟩
    | 1,.blank => ⟨4,z,.left⟩
    | 2,.input _ => ⟨2,.input true,.left⟩
    | 2,_ => ⟨3,z,.left⟩
    | _,.blank => ⟨halt (q == 3),z,.stay⟩
    | _,_ => ⟨q,z,.left⟩

theorem erase (d : Nat) (l r : Strip) :
    Path machine (view 1 l (bits true d ++ r)) d (view 1 (bits false d ++ l) r) := by
  induction d generalizing l with
  | zero => exact .refl _
  | succ d ih =>
    have p := TapeView.right l (bits true d ++ r) (M := machine)
      (p := 1) (q := 1) (x := .input true) (y := .input false) rfl rfl
    have e : bits false (d+1) ++ l = bits false d ++ .input false :: l := by
      rw [bits,List.replicate_succ',List.append_assoc]; rfl
    rw [e,show bits true (d+1) = .input true :: bits true d by rfl,Nat.add_comm d 1]
    exact join p (ih _)

theorem restore (d : Nat) (l r : Strip) (ne : l ≠ []) (p : Fin 7) (b : Bool)
    (live : machine.answer p = none)
    (step : machine.transition p (.input false) = ⟨p,.input b,.left⟩) :
    Path machine (prev p (bits false d ++ l) r) d (prev p l (bits b d ++ r)) := by
  have t := TapeSweep.reverse (List.replicate d ()) (fun _ => Symbol.input false)
    (fun _ => Symbol.input b) r ne live (fun _ => step)
  simpa [bits] using t

theorem moveBack (b : Bool) (d : Nat) (l r : Strip) (ne : l ≠ []) :
    Path machine (prev (ret b) (bits false d ++ sep :: l) r) (d+1)
      (prev (ret b) l (sep :: (bits false d ++ r))) := by
  have p := restore d (sep :: l) r (by simp) (ret b) false
    (by cases b <;> rfl) (by cases b <;> rfl)
  exact join p (back (bits false d ++ r) ne (by cases b <;> rfl) (by cases b <;> rfl))

end ATL.Complexity.SATProfileCarry
