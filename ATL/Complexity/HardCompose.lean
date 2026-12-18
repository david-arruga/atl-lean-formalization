import ATL.Complexity.HardDeadlineMachine

/-! Composition rules for tree fields emitted by tape routines.
The input position and the entire bank are preserved by each field. -/
namespace ATL.Complexity.HardCompose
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

def tree (f : F p) := putTree f.toInput []
def Prints (i : Position w) (h : Nat) (t : Tape) (R : Routine) (f : F p) :=
  Call i h R t t true (tree f)

def before (bs : Word) (R : Routine) := HardAtomPrint.seq (literal bs) R
def inv (R : Routine) := before negBits R
def alt (R S : Routine) := before orBits (HardAtomPrint.seq R S)
def pair (R S : Routine) := inv (alt (inv R) (inv S))
def arrow (R S : Routine) := alt (inv R) S
def someNext (R : Routine) := inv (before [false,true,true,false] (inv R))

theorem negative (hf : Prints i h t R f) : Prints i h t (inv R) (.neg f) :=
  seq_run (literal_run i h t negBits) hf

theorem choice (hf : Prints i h t R f) (hg : Prints i h t S g) :
    Prints i h t (alt R S) (.disj f g) := by
  have eq : tree (CTL.Formula.disj f g) = orBits ++ (tree f ++ tree g) := by
    unfold tree
    rw [← putTree_append,List.nil_append]
    rfl
  rw [Prints,eq]
  exact seq_run (literal_run i h t orBits) (seq_run hf hg)

theorem conjunction (hf : Prints i h t R f) (hg : Prints i h t S g) :
    Prints i h t (pair R S) (both f g) :=
  negative (choice (negative hf) (negative hg))

theorem implies (hf : Prints i h t R f) (hg : Prints i h t S g) :
    Prints i h t (arrow R S) (imp f g) := choice (negative hf) hg

theorem existsNext (hf : Prints i h t R f) : Prints i h t (someNext R) (ex f) := by
  apply negative
  exact seq_run (literal_run i h t [false,true,true,false]) (negative hf)

variable {α : Type} {v : Fin p} {body : α → F p} {make : α → Routine}
def many (R : Routine) (make : α → Routine) (l : List α) :=
  l.foldr (fun x z => pair (make x) z) (alt R (inv R))
def pick (R : Routine) (make : α → Routine) (l : List α) :=
  inv (many R (fun x => inv (make x)) l)

theorem allList (l : List α) (base : Prints i h t R (.atom v))
    (ok : ∀ x, Prints i h t (make x) (body x)) :
    Prints i h t (many R make l) (every v l body) := by
  induction l with
  | nil => exact choice base (negative base)
  | cons x xs ih => exact conjunction (ok x) ih

theorem anyList (l : List α) (base : Prints i h t R (.atom v))
    (ok : ∀ x, Prints i h t (make x) (body x)) :
    Prints i h t (pick R make l) (anyOf v l body) :=
  negative (allList l base fun x => negative (ok x))

end ATL.Complexity.HardCompose
