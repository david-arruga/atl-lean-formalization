import ATL.Complexity.FieldMotion

/-! A single finite symbol carries the active lookup symbol, a saved
neighbour, a directory tag and an optional result. Code zero is blank. -/
namespace ATL.Complexity.FieldCell
open DecisionLink

inductive Tag where
  | plain | first | more | last
  deriving DecidableEq

structure Aux where
  tag : Tag
  out : Option Bool
  saved : Option Bool
  deriving DecidableEq

abbrev Cell := Symbol 21
abbrev Big := Symbol 864
abbrev Layer := Int → Aux

def sym : Cell → Nat
  | .blank => 0
  | .input b => if b then 2 else 1
  | .work i => i.val+3

def unsym (n : Nat) : Cell :=
  if n = 0 then .blank else if n = 1 then .input false else
  if n = 2 then .input true else .work ⟨(n-3)%21,by omega⟩

theorem limit (x : Cell) : sym x < 24 := by
  cases x <;> simp [sym] <;> (try split) <;> omega

theorem back (x : Cell) : unsym (sym x) = x := by
  cases x with
  | blank => rfl
  | input b => cases b <;> rfl
  | work i => simp [sym,unsym,Nat.mod_eq_of_lt i.isLt]

def tri : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def untri (n : Nat) := if n = 0 then none else some (n == 2)

def code (a : Aux) :=
  (match a.tag with | .plain => 0 | .first => 1 | .more => 2 | .last => 3)
    + 4*(tri a.out + 3*tri a.saved)

def decode (n : Nat) : Aux :=
  ⟨match n%4 with | 0 => .plain | 1 => .first | 2 => .more | _ => .last,
    untri (n/4%3),untri (n/12)⟩

theorem small (a : Aux) : code a < 36 ∧ decode (code a) = a := by
  obtain ⟨tag,o,s⟩ := a
  rcases o with _ | (_ | _) <;> rcases s with _ | (_ | _) <;> cases tag <;> decide

def pack (a : Aux) (x : Cell) : Big :=
  let n := code a*24+sym x
  if n = 0 then .blank else .work ⟨n,by
    have := (small a).1
    have := limit x
    unfold n
    omega⟩

def index : Big → Nat
  | .work i => i.val
  | _ => 0

def read (x : Big) := (decode (index x/24),unsym (index x%24))

theorem unpack (a : Aux) (x : Cell) : read (pack a x) = (a,x) := by
  have e : index (pack a x) = code a*24+sym x := by
    simp only [pack]
    split
    · exact (by rename_i h; rw [h]; rfl)
    · rfl
  have := limit x
  rw [read,e,show (code a*24+sym x)/24 = code a by omega,
    show (code a*24+sym x)%24 = sym x by omega,(small a).2,back]

def tape (a : Layer) (s : Tape 21) : Tape 864 := fun i => pack (a i) (s i)

end ATL.Complexity.FieldCell
