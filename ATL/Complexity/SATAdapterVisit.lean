import ATL.Complexity.SATAdapterScan

/-! Enter the row scan from the digit strip and return to it
on either answer. The current profile survives both transfers. -/
namespace ATL.Complexity.SATAdapterVisit
open Encoding SATMatrixTape SATAdapterBridge SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting

def visitor := follow (work SATRankReturn.rewind)
  (BooleanLink.machine (fun y _ => y) SATAdapterScan.machine.2 (work SATRankReturn.jump))
def cost (n : Nat) := SATAdapterScan.cost n+7
def promote {q : Nat} (M : Machine q SATSizeLayout.width) := SATAdapterCodec.lift sizeView M
def lifted (s : Tape SATSizeLayout.width) := SATAdapterCodec.joinTape sizeView empty s

theorem promote_call {q : Nat} {M : Machine q SATSizeLayout.width} {i j : Int}
    {s u : Tape SATSizeLayout.width} {t : Nat} {y : Bool} (p : Call M i s t y j u) :
    Call (promote M) i (lifted s) t y j (lifted u) :=
  SATAdapterCodec.call sizeView empty p

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "s" => SATChildView.clean (atRow x p v d)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (lt : k < (m+m+1)^x.players) :
    let u := lifted (SATProfileWorkspace.atIndex s x.players (m+m) k)
    ∃ t ≤ cost B, Call visitor 0 u t (SATProfileSearch.test x (rows x v)[i.val] (rows x v)
      (SATProfileStrip.code (m+m) x.players k)) 0 u := by
  let a := SATMembership.ink x p (SATSnapshot.bank v d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits v)
  have e : SATRegisterTape.tape x a b SATPins.empty = s := by
    rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
    exact SATChildView.blank x p v d
  have := SATRegisterAddress.capacity x
  have back : Call SATRankReturn.rewind 0 s 4 true (-3) s := by
    rw [← e]
    exact SATChildQueries.parent (SATQueryTape.stack x b SATPins.empty)
      (SATLocalSweep.restore x a 0 (by omega) (by omega))
  obtain ⟨_,le,h⟩ := SATAdapterScan.call x v p d i k pos reach cur lt
  have eq : lifted (SATProfileWorkspace.atIndex s x.players (m+m) k) =
      board (SATAdapterPorts.store x k) s := size_board _ _
  dsimp only
  rw [eq]
  exact ⟨_,by unfold cost; omega,pass (working _ back)
    (BooleanLink.call (fun y _ => y) h (working _ (SATRankReturn.advance s)))⟩

end ATL.Complexity.SATAdapterVisit
