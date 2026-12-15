import ATL.Complexity.UnaryAgreement

/-! Two counter tracks and a mask bit in one finite symbol.
The all-clear blank is the physical blank. -/
namespace ATL.Complexity.PairCell
open WidthControl DecisionLink

abbrev Cell := Symbol 72
abbrev Bits := Int → Bool

def number : Cell3 → Nat
  | .blank => 0
  | .input b => if b then 2 else 1
  | .work i => i.val+3

def symbol (i : Nat) : Cell3 :=
  if i = 0 then .blank else if i = 1 then .input false else
  if i = 2 then .input true else .work ⟨(i-3)%3,by omega⟩

theorem limit (x : Cell3) : number x < 6 := by
  cases x <;> simp [number] <;> (try split) <;> omega

theorem back (x : Cell3) : symbol (number x) = x := by
  cases x with
  | blank => rfl
  | input b => cases b <;> rfl
  | work i => simp [symbol,number,Nat.mod_eq_of_lt i.isLt]

def pack (b : Bool) (x y : Cell3) : Cell :=
  let n := (if b then 36 else 0)+6*number x+number y
  if n = 0 then .blank else .work ⟨n,by
    have := limit x
    have := limit y
    unfold n
    split <;> omega⟩

def read (z : Cell) : Bool × Cell3 × Cell3 :=
  let n := match z with
    | .work i => i.val
    | _ => 0
  (decide (36 ≤ n),symbol (n/6%6),symbol (n%6))

theorem unpack (b : Bool) (x y : Cell3) : read (pack b x y) = (b,x,y) := by
  have := limit x
  have := limit y
  have f (m : Nat) (e : m = number x) : symbol m = x := e ▸ back x
  have g (m : Nat) (e : m = number y) : symbol m = y := e ▸ back y
  cases b <;> simp only [pack,Bool.false_eq_true,if_false,if_true] <;>
    split <;> simp only [read,Prod.mk.injEq] <;>
    exact ⟨by simp <;> omega, f _ (by omega),g _ (by omega)⟩

def tape (m : Bits) (s v : Tape 3) : Tape 72 := fun i => pack (m i) (s i) (v i)

end ATL.Complexity.PairCell
