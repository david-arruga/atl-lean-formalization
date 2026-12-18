import ATL.Complexity.HardCarry

/-! Universal next with an empty coalition mask and the two implications
which force a child bit to agree with the parent expression. -/
namespace ATL.Complexity.HardUpdate
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame HardNames HardDouble HardAccumulator HardAtomSpace OutputLoop
open HardLiveAtom HardRowBank HardCompose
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

def nextAll (R : Routine) := before [false,true,true,false] R
def force (guard val atom : Routine) :=
  pair (arrow val (nextAll (arrow guard atom)))
    (arrow (inv val) (nextAll (arrow guard (inv atom))))

theorem next_ok {R : Routine} {f : F p} (h : Prints I G t R f) :
    Prints I G t (nextAll R) (ax f) :=
  seq_run (literal_run I G t [false,true,true,false]) h

theorem force_ok {R S T : Routine} {guard val : F p} {v : Fin p}
    (hg : Prints I G t R guard) (hv : Prints I G t S val) (ha : Prints I G t T (.atom v)) :
    Prints I G t (force R S T) (HardStep.force guard val v) :=
  HardCompose.conjunction
    (HardCompose.implies hv (next_ok (HardCompose.implies hg ha)))
    (HardCompose.implies (negative hv) (next_ok (HardCompose.implies hg (negative ha))))

def program (n a k : Nat) (b : Kind) (guard val : Routine) :=
  HardCarry.fold .outer (HardMirror.useIndex (HardLimit.test k (extra b)))
    (force guard val (outer n a k b)) (fixed n a k b)

theorem run {R S : Routine} {guard : F (count n a (span k w.length))}
    {val : Nat → F (count n a (span k w.length))}
    (room : Room n a k c w) (s : RowState c k w t 0 0 0) (b : Kind)
    (hg : ∀ j, ∀ u, RowState c k w u 0 j 0 → Prints I G u R guard)
    (hv : ∀ j < D+extra b, ∀ u, RowState c k w u 0 j 0 → Prints I G u S (val j)) :
    Prints I G t (program n a k b R S) (HardStep.rule (field N b) (D+extra b) guard val) := by
  apply HardCarry.fold_ok (b := .outer) (x := 0) s (fit room b)
    (fun _ _ bank => check room bank b) _ (fixed_ok room s b)
  intro j lt u bank
  exact force_ok (hg j u bank) (hv j lt u bank) (outer_ok room bank b lt)

end ATL.Complexity.HardUpdate
