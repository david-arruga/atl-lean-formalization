import ATL.Complexity.ATSPrintIndexFinal
import ATL.Complexity.ATSReplayWiring

/-! MC-011. Seven source fields suffice for the complete stack
printer. The cardinality feeds three distinct counter stacks. All
other input, temporary and output tracks start empty. The routing
can be used with the fixed simultaneous mirrors of Program.join. -/
namespace ATL.Complexity.ATSPrintIndex.Final
open Encoding ATSStack

inductive Field where
  | count | depth | table | size | start | atoms | players
  deriving DecidableEq

instance : Listing Field where
  data := [.count,.depth,.table,.size,.start,.atoms,.players]
  mem i := by cases i <;> simp

private def tablePin : TablePins → Option Field
  | .inl (.inr i) => if i.val = 0 then some .table else none
  | .inl (.inl (.inl (.inl (.inl (.inl .size))))) => some .size
  | _ => none

def pins : Tracks → Option Field
  | .inr .count => some .players
  | .inl (.inr .count) => some .atoms
  | .inl (.inl (.inr .count)) => some .size
  | .inl (.inl (.inl (.inr .input))) => some .start
  | .inl (.inl (.inl (.inr .size))) => some .size
  | .inl (.inl (.inl (.inl (.inr i)))) => tablePin i
  | .inl (.inl (.inl (.inl (.inl .count)))) => some .count
  | .inl (.inl (.inl (.inl (.inl .depth)))) => some .depth
  | _ => none

variable {k p N : Nat}

def compact (root : Fin N) (f : Fin N → Listed.Row k p N) (steps : Nat) :
    Stacks Field Bool
  | .count => unary (k-1)
  | .depth => unary steps
  | .table => tableInput f
  | .size => unary N
  | .start => unary root.val
  | .atoms => unary p
  | .players => unary k

theorem expand (root : Fin N) (f : Fin N → Listed.Row k p N) (steps : Nat) :
    Program.route pins [] (compact root f steps) = Join.set dst (prepare root f steps) [] := by
  funext i
  rcases i with (((((s|t)|a)|n)|b)|c)
  · cases s <;> rfl
  · rcases t with ((((((j|j)|j)|j)|j)|j)|j)
    · cases j <;> rfl
    · have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · rfl
    · have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases h with rfl|rfl|rfl <;> rfl
    · rfl
  · cases a <;> rfl
  · cases n <;> rfl
  · cases b <;> rfl
  · cases c <;> rfl

end ATL.Complexity.ATSPrintIndex.Final
