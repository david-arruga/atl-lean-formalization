import ATL.Complexity.FixedFold

/-! Universal next with an empty coalition mask and the two implications
which force a child bit to agree with the parent expression. -/
namespace ATL.Complexity.FixedUpdate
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
open HardBitField
open HardAtomPrint
open HardCompose (before pair arrow inv)
open FixedWire

def nextAll (R : Routine) := before (axBits r) R
def force (guard val atom : Routine) :=
  pair (arrow val (nextAll r (arrow guard atom)))
    (arrow (inv val) (nextAll r (arrow guard (inv atom))))

variable {r}
theorem next_ok {R : Routine} {f : F p} (h : Prints r I G t R f) :
    Prints r I G t (nextAll r R) (ax f) := by
  rw [Prints,ax_bits]
  exact seq_run (literal_run I G t (axBits r)) h

theorem force_ok {R S T : Routine} {guard val : F p} {v : Fin p}
    (hg : Prints r I G t R guard) (hv : Prints r I G t S val) (ha : Prints r I G t T (.atom v)) :
    Prints r I G t (force r R S T) (HardStep.force guard val v) :=
  FixedCompose.conjunction
    (FixedCompose.implies hv (next_ok (FixedCompose.implies hg ha)))
    (FixedCompose.implies (negative hv) (next_ok (FixedCompose.implies hg (negative ha))))

variable (r)
def program (n a k : Nat) (b : Kind) (guard val : Routine) :=
  HardCarry.fold .outer (HardMirror.useIndex (HardLimit.test k (extra b)))
    (force r guard val (outer n a k b)) (fixed n a k b)

variable {r}
theorem run {R S : Routine} {guard : F (count n a (span k w.length))}
    {val : Nat → F (count n a (span k w.length))}
    (room : Room n a k c w) (s : RowState c k w t 0 0 0) (b : Kind)
    (hg : ∀ j, ∀ u, RowState c k w u 0 j 0 → Prints r I G u R guard)
    (hv : ∀ j < D+extra b, ∀ u, RowState c k w u 0 j 0 → Prints r I G u S (val j)) :
    Prints r I G t (program r n a k b R S) (HardStep.rule (field N b) (D+extra b) guard val) := by
  apply FixedFold.fold_ok (b := .outer) (x := 0) s (fit room b)
    (fun _ _ bank => check room bank b) _ (atom (fixed_ok room s b))
  intro j lt u bank
  exact force_ok (hg j u bank) (hv j lt u bank) (atom (outer_ok room bank b lt))

end ATL.Complexity.FixedUpdate
