import ATL.Complexity.ATSStackColumn
import ATL.Complexity.ATSStackListing

/-! A one-tape compiler for simultaneous stack edits. Each scan erases
the old top and writes new columns one cell to the right. The one-cell
delay allows all pops and pushes in a single sweep. At the first blank
the machine flushes one more column, then walks back to the erased cell.
Even an empty column has a nonblank work code. -/
namespace ATL.Complexity.ATSStack

inductive PC (Q K A : Type) where
  | ready (q : Q)
  | scan (q : Q) (es : Edits K A) (prev : Option (Column K A)) (cur : Column K A)
  | flush (q : Q) (es : Edits K A) (cur : Column K A)
  | back (q : Q)

variable {Q K A : Type}

def PC.ofChoice :
    Q ⊕ (Q × Edits K A × Option (Column K A) × Column K A) ⊕
      (Q × Edits K A × Column K A) ⊕ Q → PC Q K A
  | .inl q => .ready q
  | .inr (.inl (q,es,u,v)) => .scan q es u v
  | .inr (.inr (.inl (q,es,u))) => .flush q es u
  | .inr (.inr (.inr q)) => .back q

variable [Listing Q] [Listing K] [Listing A]
open Listing
noncomputable section

instance : Listing (PC Q K A) := Listing.ofMap PC.ofChoice (by
  intro p
  cases p with
  | ready q => exact ⟨.inl q,rfl⟩
  | scan q es u v => exact ⟨.inr (.inl (q,es,u,v)),rfl⟩
  | flush q es u => exact ⟨.inr (.inr (.inl (q,es,u))),rfl⟩
  | back q => exact ⟨.inr (.inr (.inr q)),rfl⟩)

abbrev Letter (K A : Type) [Listing K] [Listing A] := Symbol (size (Column K A))
abbrev Step (Q K A : Type) [Listing Q] [Listing K] [Listing A] :=
  Instruction (size (PC Q K A)) (size (Column K A))

def put (c : Column K A) : Letter K A := .work (code c)

def go (p : PC Q K A) (y : Letter K A) (m : Motion) : Step Q K A :=
  ⟨code p,y,m⟩

namespace Program
variable (P : Program Q K A)

def unpack : Letter K A → Column K A
  | .blank => emptyCol
  | .input b => P.fromBit b
  | .work i => read i

omit [Listing Q] in
@[simp] theorem unpack_put (c : Column K A) : P.unpack (put c) = c := by
  simp [unpack,put]

def out : PC Q K A → Option Bool
  | .ready q => P.answer q
  | _ => none

def micro : PC Q K A → Letter K A → Step Q K A
  | .ready q,x =>
    let cmd := P.instruction q (P.unpack x)
    go (.scan cmd.1 cmd.2 none (P.unpack x)) .blank .right
  | .scan q es u v,x =>
    let y := put (shift es u v (P.unpack x))
    match x with
    | .blank => go (.flush q es v) y .right
    | _ => go (.scan q es (some v) (P.unpack x)) y .right
  | .flush q es v,_ =>
    go (.back q) (put (shift es (some v) emptyCol emptyCol)) .left
  | .back q,.blank => go (.ready q) .blank .right
  | .back q,x => go (.back q) x .left

def compile : Machine (size (PC Q K A)) (size (Column K A)) where
  start := code (PC.ready (K := K) (A := A) P.start)
  answer x := P.out (read x)
  transition x y := P.micro (read x) y

theorem compile_step (w : List Bool) (t : Nat) (p z : PC Q K A)
    (y : Letter K A) (m : Motion)
    (h : (P.compile.run w t).control = code p)
    (l : P.out p = none)
    (s : P.micro p ((P.compile.run w t).tape (P.compile.run w t).head) = go z y m) :
    (P.compile.run w (t+1)).control = code z ∧
    (P.compile.run w (t+1)).head = (P.compile.run w t).head + m.offset ∧
    (P.compile.run w (t+1)).tape (P.compile.run w t).head = y := by
  have a : P.compile.answer (P.compile.run w t).control = none := by
    rw [h]; simpa only [compile,read_code] using l
  have b : P.compile.transition (P.compile.run w t).control
      ((P.compile.run w t).tape (P.compile.run w t).head) = go z y m := by
    rw [h]
    change P.micro (read (code p)) _ = _
    rw [read_code]; exact s
  rw [Machine.run,Machine.tick,a]
  simp only [b,go,if_pos, and_self]

theorem compile_away (w : List Bool) (t : Nat) (i : Int)
    (h : i ≠ (P.compile.run w t).head) :
    (P.compile.run w (t+1)).tape i = (P.compile.run w t).tape i := by
  rw [Machine.run,P.compile.tick_tape _ _ h]

end Program
end
end ATL.Complexity.ATSStack
