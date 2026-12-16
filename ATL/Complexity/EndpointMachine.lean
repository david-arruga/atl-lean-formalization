import ATL.Complexity.EndpointDirectory

/-! Row dispatch, width scan and prefix traversal in one machine.
The width pass and the traversal read the same directory. The exit
from a row updates both the state number and the proposal offset. -/
namespace ATL.Complexity.EndpointMachine
open WordPath EndpointDirectory EndpointPair PrefixMachine
variable {k q p : Nat}

inductive Reg (q : Nat) where
  | load (i b : Nat) (c : Cursor)
  | width (s : Fin q) (b : Nat) (c : Cursor) (z : PrefixWidth.Reg)
  | walk (s : Fin q) (b w : Nat) (z : State)
  | done (b : Nat) (c : Cursor)

variable (d : Data q p) (a : Fin k → Bool) (P : Fin q → Bool) (m : Nat)
local notation "C" => config d a P

def tick : Reg q → Reg q
  | .load i b c =>
    if h : i < q then .width ⟨i,h⟩ b c ⟨0,1⟩ else .done b c
  | .width s b c z =>
    let u := C s m b
    if (PrefixWidth.scan u).halt z then .walk s b z.w (PrefixRow.start u c)
    else .width s b c ((PrefixWidth.scan u).tick z)
  | .walk s b w z =>
    let u := C s m b
    if (machine u).halt z then .load (s.val+1) (b+w) z.s.c
    else .walk s b w ((machine u).tick z)
  | z => z

def legal (B : Nat) : Reg q → Prop
  | .load i b c => i ≤ q ∧ q ≤ B ∧ b ≤ B ∧ c.left ≤ m ∧ m ≤ B
  | .width s b _ z =>
    let u := C s m b
    u.height ≤ B ∧ z.n ≤ B ∧ z.w ≤ B ∧
      ((PrefixWidth.scan u).halt z = false → (PrefixWidth.scan u).legal B z)
  | .walk s b w z =>
    let u := C s m b
    (if (machine u).halt z then s.val+1 ≤ B ∧ b+w ≤ B else (machine u).legal B z)
  | _ => False

def writer : Machine (Reg q) := ⟨tick d a P m,legal d a P m,fun r =>
  match r with
  | .done .. => true
  | _ => false⟩

local notation "W" => writer d a P m

variable (s : Fin q) (b : Nat) {B n : Nat}
local notation "U" => config d a P s m b

theorem widths (c : Cursor) {z y : PrefixWidth.Reg}
    (h : Path (PrefixWidth.scan U) B z n y) :
    Path W B (.width s b c z) n (.width s b c y) := by
  induction h with
  | refl => exact .refl _
  | @step z y n live ok _ ih =>
    refine .step rfl ?_ ?_
    · have l := ok
      simp only [PrefixWidth.scan] at l
      exact ⟨l.2.1,Nat.le_trans (Nat.le_of_lt l.1) l.2.1,l.2.2.2.2.2.2,fun _ => ok⟩
    · simp only [writer,tick,live,Bool.false_eq_true,if_false]
      exact ih

theorem walks (w : Nat) {z y : State} (h : Path (machine U) B z n y) :
    Path W B (.walk s b w z) n (.walk s b w y) := by
  induction h with
  | refl => exact .refl _
  | step live ok _ ih =>
    refine .step rfl ?_ ?_
    · simp only [writer,legal,live,Bool.false_eq_true,if_false]; exact ok
    · simp only [writer,tick,live,Bool.false_eq_true,if_false]; exact ih

end ATL.Complexity.EndpointMachine
