import ATL.Complexity.FixedTable

/-! The inner loop prints all lower bits of an increment or decrement.
The empty conjunction is the terminal tautology, including at bit zero. -/
namespace ATL.Complexity.FixedFold
variable (r : Nat)
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank FixedCompose
variable {c k n a : Nat} {w xs : Word} {t u : Tape} {j x : Nat}
local notation "D" => span k w.length
local notation "N" => names n a D
local notation "W" => widthAt c w
local notation "G" => offset c 7 w
local notation "I" => (0 : Position w)
open HardCounter HardLogic
variable {p : Nat}
open HardBitField HardAtomPrint

open FixedWire HardDeadline HardFirstAtom

theorem fields (l : List Nat) (v : Fin p) (body : Nat → F p) :
    wire r (every v l body) =
      l.flatMap (fun j => introBits ++ (wire r (body j) ++ negBits)) ++ wire r (top v) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change wire r (both (body j) (every v l body)) = _
    rw [pair_bits,ih]
    simp only [HardDeadlineWord.lead,List.flatMap_cons,List.append_assoc]

variable {r}
theorem fold_ok {b : Axis} {limit : Nat} {test R base : Routine}
    {v : Fin p} {body : Nat → F p}
    (s : Live c k w t x 0 b) (fit : limit < 2^W)
    (check : ∀ j, ∀ u, Live c k w u x j b → Call I G test u u (decide (j = limit)) [])
    (emit : ∀ j < limit, ∀ u, Live c k w u x j b → Prints r I G u R (body j))
    (endAtom : Prints r I G t base (.atom v)) :
    Prints r I G t (HardCarry.fold b test R base) (every v (List.range limit) body) := by
  rw [Prints,fields]
  apply seq_run _ (choice endAtom (negative endAtom))
  apply HardNested.run fit check _ s
  intro l lt u bank
  exact seq_run (literal_run I G u HardFirstAtom.introBits)
    (seq_run (emit l lt u bank) (literal_run I G u HardDeadline.negBits))

end ATL.Complexity.FixedFold
