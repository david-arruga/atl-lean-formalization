import ATL.Complexity.ATSStack
import ATL.Complexity.ATSOracleTape

/-! Synchronous stack programs with a write-only oracle buffer.
An ordinary edit may emit one bit. Submitting the current word clears
the buffer, selects one of two controls and leaves all stacks unchanged.
The program cannot inspect the buffer. -/
namespace ATL.Complexity.ATSStack.Oracle
open Encoding

inductive OpCode (Q K A : Type) where
  | ordinary (next : Q) (es : Edits K A) (bit : Option Bool)
  | ask (negative positive : Q)

structure Table (Q K A : Type) where
  start : Q
  answer : Q → Option Bool
  instruction : Q → Column K A → OpCode Q K A
  input : K → Option (Bool → A)

structure State (Q K A : Type) where
  control : Q
  stacks : Stacks K A
  buffer : Word

structure Delivery (Q K A : Type) where
  control : Q
  edits : Edits K A
  buffer : Word

variable {Q K A : Type} (P : Table Q K A) (O : Word → Bool)

def respond (v : Word) : OpCode Q K A → Delivery Q K A
  | .ordinary q es bit => ⟨q,es,v ++ bit.toList⟩
  | .ask l r => ⟨if O v then r else l, fun _ => .stay,[]⟩

def issue (s : State Q K A) := P.instruction s.control (tops s.stacks)

def submitted (s : State Q K A) : Option Word :=
  match P.answer s.control with
  | some _ => none
  | none => match issue P s with
    | .ordinary .. => none
    | .ask .. => some s.buffer

def deliver (s : State Q K A) : Delivery Q K A := respond O s.buffer (issue P s)

def initial (w : Word) : State Q K A :=
  ⟨P.start, fun k => match P.input k with
    | none => []
    | some f => w.map f, []⟩

def tick (s : State Q K A) : State Q K A :=
  match P.answer s.control with
  | some _ => s
  | none =>
    let d := deliver P O s
    ⟨d.control,edit d.edits s.stacks,d.buffer⟩

def run (w : Word) : Nat → State Q K A
  | 0 => initial P w
  | t+1 => tick P O (run w t)

def observe (w : Word) (t : Nat) := P.answer (run P O w t).control

def DecidesWithin (L : Language) (T : Nat → Nat) : Prop :=
  ∀ w, ∃ t ≤ T w.length, ∃ b, observe P O w t = some b ∧ (b = true ↔ L w)

theorem ask_unchanged (s : State Q K A) {l r : Q}
    (h : issue P s = .ask l r) (live : P.answer s.control = none) :
    tick P O s = ⟨if O s.buffer then r else l,s.stacks,[]⟩ := by
  simp only [tick,live,deliver,h,respond]
  rfl

end ATL.Complexity.ATSStack.Oracle
