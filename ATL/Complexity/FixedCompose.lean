import ATL.Complexity.FixedWire

/-! Composition rules for tree fields emitted by tape routines.
The input position and the entire bank are preserved by each field. -/
namespace ATL.Complexity.FixedCompose
variable (r : Nat)
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator
variable {c k n a : Nat} {w xs : Word} {t u : Tape}
open HardAtomSpace OutputLoop
local notation "D" => span k w.length
local notation "P" => count n a D
local notation "W" => widthAt c w
local notation "L" => offset c 3 w
local notation "H" => offset c 4 w
open HardAtomPrint HardAtomMarker
local notation "N" => names n a D
variable {j : Nat}
local notation "A" => offset c 5 w
open HardLiveAtom
open HardLogic HardDeadline HardFirstAtom
variable {p h : Nat} {i : Position w} {R S : Routine} {f g : F p}

open HardCompose (before inv alt pair arrow many pick)
open FixedWire

def Prints (i : Position w) (h : Nat) (t : Tape) (R : Routine) (f : F p) :=
  Call i h R t t true (wire r f)

def someNext (R : Routine) := inv (before (axBits r) (inv R))

variable {r}

theorem lift (hf : HardCompose.Prints i h t R f) (hp : Plain f) :
    Prints r i h t R f := by
  rw [Prints,plain r hp]
  exact hf

theorem atom {v : Fin p} (hf : HardCompose.Prints i h t R (.atom v)) :
    Prints r i h t R (.atom v) := lift hf trivial

theorem negative (hf : Prints r i h t R f) : Prints r i h t (inv R) (.neg f) :=
  seq_run (literal_run i h t negBits) hf

theorem choice (hf : Prints r i h t R f) (hg : Prints r i h t S g) :
    Prints r i h t (alt R S) (.disj f g) := by
  rw [Prints,alt_bits]
  exact seq_run (literal_run i h t orBits) (seq_run hf hg)

theorem conjunction (hf : Prints r i h t R f) (hg : Prints r i h t S g) :
    Prints r i h t (pair R S) (both f g) :=
  negative (choice (negative hf) (negative hg))

theorem implies (hf : Prints r i h t R f) (hg : Prints r i h t S g) :
    Prints r i h t (arrow R S) (imp f g) := choice (negative hf) hg

theorem existsNext (hf : Prints r i h t R f) : Prints r i h t (someNext r R) (ex f) := by
  apply negative
  rw [Prints,ax_bits]
  exact seq_run (literal_run i h t (axBits r)) (negative hf)

variable {α : Type} {v : Fin p} {body : α → F p} {make : α → Routine}
theorem allList (l : List α) (base : Prints r i h t R (.atom v))
    (ok : ∀ x, Prints r i h t (make x) (body x)) :
    Prints r i h t (many R make l) (every v l body) := by
  induction l with
  | nil => exact choice base (negative base)
  | cons x xs ih => exact conjunction (ok x) ih

theorem anyList (l : List α) (base : Prints r i h t R (.atom v))
    (ok : ∀ x, Prints r i h t (make x) (body x)) :
    Prints r i h t (pick R make l) (anyOf v l body) :=
  negative (allList l base fun x => negative (ok x))

end ATL.Complexity.FixedCompose
