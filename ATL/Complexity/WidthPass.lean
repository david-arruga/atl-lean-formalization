import ATL.Complexity.WidthControl

/-! Exact outward pass and the return over the already marked prefix. -/
namespace ATL.Complexity.WidthPass
open Encoding TapeView TapeSweep TickPath WidthControl

abbrev zero : Cell3 := .input false
abbrev one : Cell3 := .input true

def before (l : Strip) (d : Word) (r : Strip) :=
  view (3 : Label) (zero :: l) (one :: (d.map liveBit ++ zero :: r))

def bank (l : Strip) (d : Word) := d.reverse.map liveBit ++ one :: zero :: l

def found (l : Strip) (d : Word) (r : Strip) (more : Bool) :=
  view (seek more) (zero :: bank l d) r

theorem digits (l r : Strip) (m : Nat) (d : Word) :
    Path machine (view (phase m) l (d.map liveBit ++ r)) d.length
      (view (phase (m+mass d)) ((halve m d).reverse.map liveBit ++ l) r) := by
  induction d generalizing m l with
  | nil => exact .refl _
  | cons b d ih =>
    have step := right l (d.map liveBit ++ r) (active m) (digit m b)
    have h := join step (ih _ _)
    rw [Nat.add_comm] at h
    simpa only [mass,halve,List.length_cons,List.map_cons,List.cons_append,List.reverse_cons,
      List.map_append,List.append_assoc,List.map_nil,List.nil_append,Nat.add_assoc] using h

theorem outward (l r : Strip) (d : Word) :
    Path machine (before l d r) (d.length+2)
      (found l (halve 0 d) r (decide (2 ≤ mass d))) := by
  have a : Path machine (before l d r) 1
      (view (phase 0) (one :: zero :: l) (d.map liveBit ++ zero :: r)) :=
    right _ _ rfl rfl
  have b := join a (digits _ _ 0 d)
  rw [Nat.zero_add] at b
  rw [show d.length+2 = 1+d.length+1 by omega]
  exact join b (right _ _ (active _) (finish _))

theorem seek_live (m : Bool) : machine.answer (seek m) = none := by cases m <;> rfl
theorem turn_live (m : Bool) : machine.answer (turn m) = none := by cases m <;> rfl

theorem across (l : Strip) (d u : Word) (r : Strip) (m : Bool) :
    Path machine (found l d (u.map tag ++ r) m) u.length
      (view (seek m) (u.reverse.map tag ++ zero :: bank l d) r) :=
  forward u tag tag _ _ (seek_live m) (by intro b; cases m <;> cases b <;> rfl)

theorem mark (l : Strip) (d u : Word) (b : Bool) (r : Strip) (m : Bool) :
    Path machine (found l d (u.map tag ++ .input b :: r) m) (2*u.length+2)
      (prev (rewind m) (bank l d) (zero :: ((u ++ [b]).map tag ++ r))) := by
  have a := across l d u (.input b :: r) m
  have e : machine.transition (seek m) (.input b) = ⟨turn m,tag b,.left⟩ := by cases m <;> rfl
  have first := join a (back _ (by simp) (seek_live m) e)
  have rev := TapeSweep.reverse u.reverse tag tag (l := zero :: bank l d) (tag b :: r)
    (by simp) (turn_live m) (by intro x; cases m <;> cases x <;> rfl)
  rw [List.reverse_reverse,List.length_reverse] at rev
  have cmd : machine.transition (turn m) zero = ⟨rewind m,zero,.left⟩ := by cases m <;> rfl
  have ret := back (l := bank l d) (u.map tag ++ tag b :: r) (by simp [bank]) (turn_live m) cmd
  rw [show 2*u.length+2 = u.length+1+u.length+1 by omega]
  simp only [List.map_append,List.append_assoc,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  exact join (join first rev) ret

theorem missing (l : Strip) (d u : Word) (m : Bool) :
    Path machine (found l d (u.map tag ++ [.blank]) m) (u.length+1)
      (view 16 (u.reverse.map tag ++ zero :: bank l d) [.blank]) :=
  join (across ..) (stay _ _ (seek_live m) (by cases m <;> rfl))

end ATL.Complexity.WidthPass
