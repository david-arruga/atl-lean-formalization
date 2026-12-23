import ATL.Encoding.RelationChoiceFrame

/-! Replay the shared body from marker six without allocating new registers. -/
namespace ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
open ATL.Complexity ClaimGame Vertex Rows
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame.Stream OutputLoop LiveTarget
variable {n a H k c : Nat} {w : Word} {t : Tape}
local notation "D" => deadline k w.length
local notation "I" => (0 : Position w)
local notation "J" => offset c 5 w
open StateCount IndexedRepeat HardAtomPrint Addressed StateRows

open NestedAddress QuadraticOutput
variable (M : Machine n a)
local notation "P" => offset c 6 w

def statesCode (n a k : Nat) :=
  (HardAtomPrint.seq (HardAtomPrint.seq (Root.threeRows n a k)
    (HardAtomPrint.seq (Terminal.threeRows n a k false) (Terminal.threeRows n a k true)))
    (StateRows.code n a k)).farther

theorem states_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call I P (statesCode n a k) t t true
      (Root.block n a D ++ (Terminal.triple n a D false ++ Terminal.triple n a D true) ++
        StateRows.block n a D) := by
  have home := h.valid.neighbours 5 (by decide)
  exact farther home home (seq_run (seq_run (Root.threeRows_run cap h.bank)
    (seq_run (Terminal.three_run cap h.bank false) (Terminal.three_run cap h.bank true)))
    (StateRows.block_run cap h.bank))

def bodyCode (k : Nat) :=
  let roots := HardAtomPrint.seq (statesCode n a k) (RootTags.emit M k)
  let win := HardAtomPrint.seq roots (TerminalTags.emit n a k false)
  let lose := HardAtomPrint.seq win (TerminalTags.emit n a k true)
  let seed := HardAtomPrint.seq lose (SeedScan.emit M k)
  let positive := HardAtomPrint.seq seed (PositiveTags.emit M k)
  HardAtomPrint.seq positive (ChallengeTags.emit n a k)

theorem body_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call I P (bodyCode M k) t t true (body M (M.circle D w)) := by
  let B := M.circle D w
  have roots := seq_run (states_run cap h) (RootTags.block_run M cap h B)
  have win := seq_run roots (TerminalTags.three_run M cap h B false)
  have lose := seq_run win (TerminalTags.three_run M cap h B true)
  have seed := seq_run lose (SeedScan.block_run M cap h)
  have positive := seq_run seed (PositiveTags.block_run M cap h B)
  exact seq_run positive (ChallengeTags.block_run M cap h)

theorem right_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0) :
    Call I P (bodyCode M k) t t true (Preamble.table (sideGraph M (M.circle D w) true)) := by
  rw [← table]
  exact body_run M cap h

end ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
