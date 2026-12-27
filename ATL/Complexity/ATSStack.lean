import ATL.Complexity.Decision

/-! A finite-control program with a fixed set of stacks. Each instruction
inspects only the control and top symbols. Pop on an empty stack is a no-op.
Replace on an empty stack inserts the supplied letter. The one-tape compiler
requires finite listings of the control, tracks and alphabet. -/
namespace ATL.Complexity.ATSStack

class Listing (A : Type) where
  data : List A
  mem : ∀ x : A, x ∈ data

inductive Op (A : Type) where
  | stay
  | pop
  | push (x : A)
  | replace (x : A)

variable {K A Q : Type}

def Op.act : Op A → List A → List A
  | .stay, xs => xs
  | .pop, xs => xs.tail
  | .push x, xs => x :: xs
  | .replace x, xs => x :: xs.tail

abbrev Stacks (K A : Type) := K → List A
abbrev Column (K A : Type) := K → Option A
abbrev Edits (K A : Type) := K → Op A

def col (s : Stacks K A) (i : Nat) : Column K A := fun k => (s k)[i]?
def tops (s : Stacks K A) : Column K A := fun k => (s k).head?
def edit (es : Edits K A) (s : Stacks K A) : Stacks K A := fun k => (es k).act (s k)

structure Program (Q K A : Type) where
  start : Q
  answer : Q → Option Bool
  instruction : Q → Column K A → Q × Edits K A
  input : K → Option (Bool → A)

structure State (Q K A : Type) where
  control : Q
  stacks : Stacks K A

namespace Program
variable (P : Program Q K A)

def initial (w : List Bool) : State Q K A :=
  ⟨P.start, fun k => match P.input k with
    | none => []
    | some f => w.map f⟩

def tick (s : State Q K A) : State Q K A :=
  match P.answer s.control with
  | some _ => s
  | none =>
    let cmd := P.instruction s.control (tops s.stacks)
    ⟨cmd.1, edit cmd.2 s.stacks⟩

def run (w : List Bool) : Nat → State Q K A
  | 0 => P.initial w
  | t+1 => P.tick (run w t)

def observe (w : List Bool) (t : Nat) := P.answer (P.run w t).control

def DecidesWithin (L : Language) (T : Nat → Nat) : Prop :=
  ∀ w, ∃ t ≤ T w.length, ∃ b, P.observe w t = some b ∧ (b = true ↔ L w)

end Program
end ATL.Complexity.ATSStack
