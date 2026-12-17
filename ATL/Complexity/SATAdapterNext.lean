import ATL.Complexity.SATAdapterLoop
import ATL.Complexity.SATSizeClock

/-! A closed next test on a live row, with arbitrary slot owners. -/
namespace ATL.Complexity.SATAdapterNext
open Encoding SATMatrixTape SATAdapterVisit SATLive SATBankTape
open DecisionLink DecisionSeq TypeElimination.Voting

def raw := follow (promote SATSizePrepare.prepare)
  (BooleanLink.machine (fun y _ => y) SATAdapterLoop.run (promote SATSizePrepare.cleanup))
def machine := SATPairLayout.relabel SATMatrixLayout.encode raw
def cost (n : Nat) := SATSizeClock.budget n (SATAdapterVisit.cost n)

theorem clean (s : SATMatrixTape.Row) :
    SATPairLayout.image SATMatrixLayout.encode
      (lifted (SATSizeLayout.board s (fun _ => .blank))) = SATMatrixTape.clean s := by
  rw [lifted,SATAdapterBridge.size_board,SATAdapterBridge.blank,← SATMatrixLayout.convert]
  funext i
  exact SATMatrixLayout.inverse _

theorem call (x : FormulaInput) (pos : 0 < x.players) (v p d : Word)
    (reach : SATBankLoop.Reachable x v) (i : Fin (rows x v).length)
    (cur : SATLiveChecks.Current x v d p i) :
    let s := SATMatrixTape.clean (SATChildView.clean (atRow x p v d))
    ∃ t ≤ cost (encodeFormula x).length, Call machine (-3) s t (SATLiveChecks.next x v i) (-3) s := by
  let a := SATMembership.ink x p (SATSnapshot.bank v d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits v)
  have e : SATRegisterTape.tape x a b SATPins.empty = SATChildView.clean (atRow x p v d) := by
    rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
    exact SATChildView.blank x p v d
  let m := (slots x.tree).length
  obtain ⟨_,ht,r⟩ := SATSizePrepare.build x a b
  obtain ⟨_,hu,q⟩ := SATAdapterLoop.call _ (m+m) x.players
    (SATAdapterVisit.cost (encodeFormula x).length)
    (SATProfileSearch.test x (rows x v)[i.val] (rows x v))
    (fun k lt => SATAdapterVisit.call x v p d i k pos reach cur lt)
  obtain ⟨_,hv,z⟩ := SATSizePrepare.clear x a b
  rw [SATSizePrepare.initial,SATSizePrepare.ready,e,SATSizePrepare.empty] at r z
  unfold m at q
  rw [SATProfileSearch.agrees] at q
  have t := SATPairLayout.call SATMatrixLayout.encode SATMatrixLayout.inverse
    (pass (promote_call r) (BooleanLink.call (fun y _ => y) q (promote_call z)))
  rw [clean] at t
  exact ⟨_,Nat.le_trans (Nat.add_le_add ht (Nat.add_le_add hu hv))
    (SATSizeClock.bound ((SATInput.parse_iff (encodeFormula x) x).mpr ⟨rfl,pos⟩) _),t⟩

end ATL.Complexity.SATAdapterNext
