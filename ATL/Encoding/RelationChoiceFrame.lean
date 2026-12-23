import ATL.Encoding.RelationChoiceSecondTable

/-! Write the separator, unary vertex count and right start index
using the existing marker. Return to the seventh register. -/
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

def frameCode (n a k : Nat) :=
  (HardAtomPrint.seq (HardAtomPrint.seq (one true)
    (HardAtomPrint.seq (repeatCode k (Preamble.verticesAt n a 15) [true]) (one false)))
    (Root.fixed n a k 1)).farther.farther

theorem frame_run (cap : Root.Fits n a c k w) (h : Saved c k w t 0 0)
    (board : ClaimGame.Board n a D) :
    Call I (offset c 6 w) (frameCode n a k) t t true (frame M board) := by
  have fit : (Preamble.verticesAt n a 15).eval D < 2^widthAt c w := by
    rw [Preamble.vertices_eq]
    unfold Root.Fits at cap
    omega
  have count := Root.repeated h.bank.ready (Preamble.verticesAt n a 15) fit true
  rw [Preamble.vertices_eq] at count
  have bits (m : Nat) : List.replicate m true ++ [false] = putHeader m [] := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,List.cons_append,ih,putHeader]
  have unary := seq_run count (one_run I false (offset c 4 w) t)
  rw [bits] at unary
  have idx := Root.fixed_run cap h.bank.ready (sideGraph M board true).start
  rw [start] at idx
  have home := h.valid.neighbours 5 (by decide)
  have mid := h.bank.valid.neighbours 4 (by decide)
  exact farther home home (farther mid mid
    (seq_run (seq_run (one_run I true (offset c 4 w) t) unary) idx))

end ATL.Encoding.Listed.Relation.ChoiceGraph.SecondTable
