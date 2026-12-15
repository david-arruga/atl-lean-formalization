import ATL.Complexity.CountDebit

/-! Return to the uniquely tagged data cell. The final sweep restores
the unary count in place before removing the data tag. -/
namespace ATL.Complexity.CountReturn
open Encoding TickPath TapeView TapeSweep WidthControl WidthPass WidthReturn CountControl
open CountRewind CountDebit

variable (m : Bool)
def exitLabel (d : Nat) : State := if d = 0 then 9 else 0
def returned (d j : Nat) : Strip := if d = 0 then units j else used j

theorem restore (d j : Nat) (l r : Strip) :
    Path (machine m) (view (returning d) l (used j ++ r)) j
      (view (returning d) (returned d j ++ l) r) := by
  cases d with
  | zero =>
    have p := forward (plain j) (fun _ => spent) (fun _ => one) l r
      (M := machine m) (p := 8) rfl (by intro; rfl)
    simpa [plain,units,raw,used,returned,returning,one] using p
  | succ d =>
    have p := forward (plain j) (fun _ => spent) (fun _ => spent) l r
      (M := machine m) (p := 7) rfl (by intro; rfl)
    simpa [plain,used,returned,returning] using p

theorem back_to_tag (d : Nat) (l : Strip) (g : Word) (b : Bool) (w : Word) :
    Path (machine m) (view (returning d) l (raw 3 g ++ tag b :: suffixCells w)) (g.length+1)
      (view (exitLabel d) (.input b :: ((raw 3 g).reverse ++ l)) (suffixCells w)) := by
  have p := forward g Symbol.input Symbol.input l (tag b :: suffixCells w)
    (M := machine m) (p := returning d) (by cases d <;> rfl)
    (by intro x; cases d <;> cases x <;> rfl)
  have endStep := right ((raw 3 g).reverse ++ l) (suffixCells w)
    (M := machine m) (p := returning d) (q := exitLabel d) (x := tag b) (y := .input b)
    (by cases d <;> rfl) (by cases d <;> cases b <;> rfl)
  rw [List.map_reverse] at p
  exact join p endStep

def next (m : Bool) (k d j : Nat) (g w : Word) :=
  if d = 0 then view (9 : State) (leftSide m k j 0 g) (suffixCells w)
  else cursor m k d j g w

theorem sweep (k d j : Nat) (g : Word) (b : Bool) (w : Word) :
    Path (machine m) (view (returning d) (units d ++ CountControl.guard m k)
      (rest j g ++ tag b :: suffixCells w)) (j+(g.length+2))
      (next m k d j (g ++ [b]) w) := by
  have a := restore m d j (units d ++ CountControl.guard m k)
    (raw 3 (false :: g) ++ tag b :: suffixCells w)
  have p := join a (back_to_tag m d _ (false :: g) b w)
  cases d <;>
    simpa [rest,next,cursor,leftSide,raw,units,plain,used,returned,exitLabel,zero,
      List.append_assoc] using p

def ticks (m : Bool) (k d j : Nat) (g : Word) :=
  (g.length+1+j+(d+1)+(lead m k).length) + ((lead m k).length+1) +
    (d+4) + (j+1+(g.length+2))

theorem cycle (k d j : Nat) (g : Word) (b : Bool) (w : Word) :
    Path (machine m) (tagged m k (d+1) j g b w) (ticks m k d j g)
      (next m k d (j+1) (g ++ [b]) w) := by
  have a := join (rewind m k (d+1) j g b w) (select ..)
  have c := join a (debit ..)
  exact join c (sweep ..)

end ATL.Complexity.CountReturn
