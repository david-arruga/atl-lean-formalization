import ATL.Complexity.SATAdapterPorts

/-! A complete live-child search per direct profile. With no
requests the live parent itself witnesses a nonempty candidate set. -/
namespace ATL.Complexity.SATAdapterScan
open Encoding SATMatrixTape SATMatrixLogic SATAdapterPorts SATLive SATBankTape
open SATProfileStrip TypeElimination.Voting DecisionLink

def scan : Test := ⟨_,SATMatrixScan.machine programs⟩
def machine := implies (onRows SATLastSlot.any) scan
def scanCost (n : Nat) := SATBankRound.budget n (2^(4*n))
  (SATMatrixMatch.budget n (SATAdapterGuard.cost n))
def cost (n : Nat) := SATLastSlot.cost n+n+4+scanCost n

variable (x : FormulaInput) (v p d : Word) (i : Fin (rows x v).length) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "ds" => code (m+m) x.players k
local notation "s" => SATChildView.clean (atRow x p v d)
local notation "ans" => SATProfileSearch.test x (rows x v)[i.val] (rows x v) ds

theorem positive (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (lt : k < (m+m+1)^x.players) (hm : 0 < m) :
    Runs scan (-3) (board (store x k) s) ans (scanCost B) := by
  let digits := MoveTable.profileOfIndex (k := m+m+1) (by omega) (n := x.players) ⟨k,lt⟩
  have e : ds = SATVoteDigits.values digits := SATProfileStrip.profile _ _ ⟨k,lt⟩
  have impl := SATAdapterPorts.ready x k pos v p d
  rw [e] at impl
  obtain ⟨_,le,path⟩ := SATMatrixScan.call x v (store x k) p d _ _ _ pos reach i cur _
    (SATProfileGuard.correct x hm digits) impl
  rw [e,SATProfileSearch.one x _ _ hm]
  have cap : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  refine ⟨_,Nat.le_trans le ?_,path⟩
  unfold scanCost SATBankRound.budget
  exact Nat.add_le_add (Nat.mul_le_mul cap (by unfold SATBankRound.price; omega)) (by omega)

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (lt : k < (m+m+1)^x.players) :
    Runs machine (-3) (board (store x k) s) ans (cost B) := by
  let a := SATMembership.ink x p (SATSnapshot.bank v d)
  let b := SATMembership.ink x (SATMaskTrace.zero (SATTableCounter.dim x)) (SATTypeBits.bits v)
  have e : SATRegisterTape.tape x a b SATPins.empty = s := by
    rw [SATRegisterTape.tape,SATLocalRead.home,SATQueryTape.clean,SATQueryTape.clean]
    exact SATChildView.blank x p v d
  have q := SATLastSlot.exists_call x a b SATPins.empty
  rw [e] at q
  have h := guard (SATMatrixLogic.rows (store x k) q)
    (fun yes => positive x v p d i k pos reach cur lt (of_decide_eq_true yes))
  by_cases hm : 0 < m
  · rw [decide_eq_true hm,Bool.not_true,Bool.false_or] at h
    exact h
  · have nz : (rows x v).head?.isSome = true := by
      have := i.isLt
      cases z : rows x v <;> simp_all
    have eq : ans = true := by rw [SATProfileSearch.test,if_pos (by omega),nz]
    rw [eq,Bool.or_true] at h
    rw [eq]
    exact h

end ATL.Complexity.SATAdapterScan
