import ATL.Complexity.SATFullGuard

/-! Discharge the obligation at one marked occurrence, restoring
the same position for the reverse source sweep. -/
namespace ATL.Complexity.SATFullNode
open Encoding SATCanvas SATLive SATBankTape
open SATLayerResult (W)
open SATLayerInterface (clean)
open DecisionLink DecisionSeq TypeElimination Voting
open SATFullClaims SATFullGuard SATSite SATLocalRead SATIntervals

def machine := SATDirectionChoice.select (stop W true) SATLayerInterface.machine
  (SATFullView.lift probe.2)
def cost (n : Nat) := 5*price n+2^(28*n+59)

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length)
local notation "B" => List.length (encodeFormula x)
local notation "s" => clean (atRow x p v d)
local notation "r" => (rows x v)[i.val]
local notation "a" => SATMembership.ink x p (SATSnapshot.bank v d)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i)
    (o : Nat) (m : Mark x o) :
    ∃ t ≤ cost B, Call machine o s t (atPos x v i o) o s := by
  obtain ⟨f,h⟩ := atMark m
  have eq : atPos x v i o = test x v i f := by
    obtain ⟨suffix,q⟩ := h.2
    rw [atPos,inspect,q,readTree_putTree]; rfl
  rw [eq]
  obtain ⟨_,le,z⟩ := SATFullGuard.call x v p d i pos reach cur o f h
  rw [home,SATQueryTape.clean] at z
  have guard := SATFullView.call z
  cases b : needed x v i f <;> rw [b] at guard
  · have yes : test x v i f = true := by
      cases f <;> simp [needed,test,request,Eventuality.claim] at b ⊢ <;> simp [b]
    rw [yes]
    exact ⟨_,Nat.add_le_add le (Nat.zero_le _),SATDirectionChoice.no _ _ guard (stopped ..)⟩
  have ex : ∃ e : Eventuality x.players x.atoms,
      At x o (SATWitnessPort.target x e).2 ∧ test x v i f = Eventuality.hasWitness x.tree e (rows x v) i := by
    cases f <;> simp only [needed,decide_eq_true_eq] at b <;> try contradiction
    case always c y => exact ⟨.escape c y,h,by simp [test,request,Eventuality.claim,b]⟩
    case «until» c y w => exact ⟨.reach c y w,h,by simp [test,request,Eventuality.claim,b]⟩
  obtain ⟨e,atO,ans⟩ := ex
  obtain ⟨_,ht,q⟩ := SATLayerInterface.call x e v o p d i pos reach atO cur
  have cap : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  rw [ans]
  exact ⟨_,Nat.add_le_add le (Nat.le_trans ht (SATLayerClock.bound _ _ cap)),
    SATDirectionChoice.yes _ _ guard q⟩

end ATL.Complexity.SATFullNode
