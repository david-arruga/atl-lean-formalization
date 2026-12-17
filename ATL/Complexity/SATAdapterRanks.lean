import ATL.Complexity.SATAdapterCount

/-! Count the current rank from its source, then the total from
the end of the word. Both traversals share one saved source. -/
namespace ATL.Complexity.SATAdapterRanks
open Encoding SATAdapterTracks SATAdapterTape SATAdapterCount SATRegisterTape
open SATSlotCoverage SATRegisterAddress DecisionLink DecisionSeq TypeElimination.Voting

def machine := follow (save .firstEnd) (follow (cycle incRank)
  (follow (row SATRegisterFind.travel) (follow (cycle incCount)
    (follow (row SATRankReturn.jump) (restore .firstEnd)))))
def cost (n : Nat) := 2*budget n+2*n+16

variable (x : FormulaInput) (a b : SATCanvas.Ink) (s : Tape 1)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "T" => SATRegisterTape.tape x a b
local notation "L" => layout s []

theorem call {i : Nat} {j : Index x} {g : Bool} (h : Address x j i g) :
    ∃ t ≤ cost B, Call machine i (board (L 0 0) (T SATPins.empty)) t true i
      (board (L m j.val) (T SATPins.empty)) := by
  let pin := SATLocalRead.anchor i
  have mark := source (L 0 0) (SATRankReturn.pin x a b i)
  have one : Increments incRank (L 0) B := by
    intro k lt
    obtain ⟨_,ht,p⟩ := SATAdapterTracks.rank s [] 0 k
    exact ⟨_,by omega,p⟩
  have two : Increments incCount (fun r => L r j.val) B := by
    intro k lt
    obtain ⟨_,ht,p⟩ := SATAdapterTracks.count s [] k j.val
    exact ⟨_,by omega,p⟩
  have hi := h.inside
  obtain ⟨_,ht,p⟩ := SATAdapterCount.call incRank x a b i _ one i (by omega)
  rw [SATRankIndex.index x i g h.enabled j h.key] at p
  have go : Call SATLocalSweep.travel (-3) (SATLocalRead.home x a) (B+4) true B
      (SATLocalRead.home x a) :=
    SATQueryTape.call x a (SATRoute.onData_call x SATPins.empty SATPins.empty (SATMarkSweep.travel x))
  have travel := source (L 0 j.val) (SATChildQueries.parent (SATQueryTape.stack x b pin) go)
  obtain ⟨_,hu,q⟩ := SATAdapterCount.call incCount x a b i _ two B (Nat.le_refl _)
  rw [SATRankIndex.total] at q
  have r := source (L m j.val) (SATRankReturn.advance (T pin))
  have z := SATClear.remove x pin .firstEnd 0 i (Nat.zero_le _) rfl
  rw [show SATPins.update pin .firstEnd none = SATPins.empty by funext l; cases l <;> rfl] at z
  exact ⟨_,by unfold cost; omega,pass mark (pass p (pass travel
    (pass q (pass r (source _ (lift_call x a b z))))))⟩

end ATL.Complexity.SATAdapterRanks
