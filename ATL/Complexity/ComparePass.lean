import ATL.Complexity.CompareControl

/-! Compare one marked bit, taking the low end first. -/
namespace ATL.Complexity.ComparePass
open Encoding TapeView TapeSweep TickPath WidthControl WidthPass WidthReturn CompareControl

def ready (l : Strip) (d u w : Word) (ok : Bool) :=
  prev (ctl ok 2) (bank l d) (zero :: (u.map tag ++ suffixCells w))

theorem begin_pass (l : Strip) (d u w : Word) (ok : Bool) :
    Path compareTM (ready l d u w ok) (d.length+3)
      (view (ctl ok (mode 0)) (one :: zero :: l)
        (d.map liveBit ++ zero :: (u.map tag ++ suffixCells w))) := by
  have rev := TapeSweep.reverse (true :: d).reverse liveBit liveBit (l := zero :: l)
    (zero :: (u.map tag ++ suffixCells w)) (by simp) (live ok 2 (by decide))
    (by intro b; rw [cmd]; cases b <;> rfl)
  rw [List.reverse_reverse,List.length_reverse,List.length_cons,← bank_eq] at rev
  have a := right l ((true :: d).map liveBit ++ zero :: (u.map tag ++ suffixCells w))
    (live ok 2 (by decide)) (x := zero) (y := zero) (q := ctl ok 3) (by rw [cmd]; rfl)
  exact join (u := 1) (join (u := 1) rev a) (right _ _ (live ok 3 (by decide)) (by rw [cmd]; rfl))

theorem digits (l r : Strip) (ok : Bool) (m : Nat) (d : Word) :
    Path compareTM (view (ctl ok (mode m)) l (d.map liveBit ++ r)) d.length
      (view (ctl ok (mode (m+mass d))) ((halve m d).reverse.map liveBit ++ l) r) := by
  induction d generalizing m l with
  | nil => exact .refl _
  | cons b d ih =>
    have step := right l (d.map liveBit ++ r) (mode_live ok m) (digit_cmd ok m b)
    have h := join step (ih _ _)
    rw [Nat.add_comm] at h
    simpa only [mass,halve,List.length_cons,List.map_cons,List.cons_append,List.reverse_cons,
      List.map_append,List.append_assoc,List.map_nil,List.nil_append,Nat.add_assoc] using h

def onDigits (l : Strip) (d u w : Word) (ok odd more : Bool) :=
  view (ctl ok (seekAt odd more)) (zero :: bank l d) (u.map tag ++ suffixCells w)

theorem halve_pass (l : Strip) (d u w : Word) (ok : Bool) :
    Path compareTM (ready l d u w ok) (2*d.length+4)
      (onDigits l (halve 0 d) u w ok (mass d%2 == 1) (decide (2 ≤ mass d))) := by
  have a := join (begin_pass l d u w ok) (digits _ _ ok 0 d)
  rw [Nat.zero_add] at a
  rw [show 2*d.length+4 = d.length+3+d.length+1 by omega]
  exact join a (right _ _ (mode_live ..) (end_cmd ..))

def popped (l : Strip) (d u w : Word) (ok more : Bool) :=
  prev (ctl ok (if more then 16 else 17))
    (u.reverse.map tag ++ zero :: bank l d) (suffixCells w)

theorem pop_bit (l : Strip) (d u w : Word) (ok odd more b : Bool) :
    Path compareTM (onDigits l d (u ++ [b]) w ok odd more) (u.length+3)
      (popped l d u (b :: w) (IndexOrder.update ok odd b) more) := by
  have sl := live ok (seekAt odd more) (by cases odd <;> cases more <;> decide)
  have pl := live ok (popAt odd more) (by cases odd <;> cases more <;> decide)
  have a := forward (u ++ [b]) tag tag (zero :: bank l d) (suffixCells w) sl
    (by intro c; rw [cmd]; cases odd <;> cases more <;> cases c <;> rfl)
  simp only [List.reverse_append,List.reverse_singleton,List.nil_append,List.map_cons,
    List.cons_append,List.length_append,List.length_cons,List.length_nil] at a
  let f := u.reverse.map tag ++ zero :: bank l d
  have rev : Path compareTM
      (view (ctl ok (seekAt odd more)) (tag b :: f) (suffixCells w)) 1
      (view (ctl ok (popAt odd more)) f (tag b :: suffixCells w)) := by
    cases w with
    | nil => exact left _ _ sl (by rw [cmd]; cases odd <;> cases more <;> rfl)
    | cons c w => exact left _ _ sl (by rw [cmd]; cases odd <;> cases more <;> rfl)
  have eq : compareTM.transition (ctl ok (popAt odd more)) (tag b) =
      issue (IndexOrder.update ok odd b) (if more then 16 else 17) (.input b) .left := by
    rw [cmd]
    cases odd <;> cases more <;> cases b <;> rfl
  exact join (u := 1) (join (u := 1) a rev) (back (l := f) (suffixCells w) (by simp [f]) pl eq)

end ATL.Complexity.ComparePass
