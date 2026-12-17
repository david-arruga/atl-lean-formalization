import ATL.Complexity.SATWitnessBank

/-! Run the physical child scan on the scattered witness bits.
Typing comes from the original live bank. The restricted bank need
neither be reachable by pruning nor contain the parent. -/
namespace ATL.Complexity.SATWitnessScan
open Encoding SATLive SATBankTape SATChoices SATScatter SATSlotRule SATSlotScan
open SATAdapterPorts SATMatrixTape SATProfileStrip TypeElimination Voting DecisionLink

variable (x : FormulaInput) (v p d prev : Word) (i : Fin (rows x v).length) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "ds" => code (m+m) x.players k
local notation "u" => scatter v prev
local notation "s" => board (store x k) (SATChildView.clean (atRow x p u d))

theorem call (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (cur : SATLiveChecks.Current x v d p i) (len : prev.length = (rows x v).length)
    (hm : 0 < m) (lt : k < (m+m+1)^x.players) :
    ∃ t ≤ SATAdapterScan.scanCost B, Call (SATMatrixScan.machine programs) (-3) s t
      (SATWitnessChildren.child x (rows x v) prev i ds) (-3) s := by
  let digits := MoveTable.profileOfIndex (k := m+m+1) (by omega) (n := x.players) ⟨k,lt⟩
  have eq : ds = SATVoteDigits.values digits := SATProfileStrip.profile _ _ ⟨k,lt⟩
  obtain ⟨j,hj,e,_⟩ := SATLiveIndex.index x v cur.live cur.mask
  have ji : i = j := Fin.ext (cur.index.trans hj.symm)
  have dense : (pick (masks (SATTableCounter.dim x)) u).map (row x) = rows x u :=
    SATChoices.transfer _ _ _
  have any (f : SATSlotRule.Row x → Bool) : (rows x u).any f =
      (pick (masks (SATTableCounter.dim x)) u).any (f ∘ row x) := by rw [← dense,List.any_map]
  have fit : Fits x u := by
    rw [Fits,SATScatter.length]
    exact (SATBankLoop.invariant x reach).1
  have cap : (u).length ≤ 2^(4*B) := by
    rw [show (u).length = _ from fit]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  have impl := SATAdapterPorts.ready x k pos u p d
  rw [eq] at impl
  rw [SATWitnessChildren.child,eq,SATProfileSearch.one x _ _ hm,
    ← SATWitnessBank.restrict x v prev len,ji,e,chooseSuccessor,List.isSome_find?,any]
  have path := SATMatrixAny.call (SATMatrixMatch.machine programs).2 (store x k) x p u d
    _ (SATMatrixMatch.budget B (SATAdapterGuard.cost B)) fit
    (fun a w hit live => SATMatrixMatch.call _ x p w _ _ programs _ _ pos
      (SATChoices.width (List.mem_of_getElem? cur.mask)) (SATChoices.width (List.mem_of_getElem? hit))
      (typed x v reach cur.mask cur.live) (typed x v reach hit (SATWitnessBank.live v prev live))
      _ (SATProfileGuard.correct x hm digits) (impl a w hit live))
  obtain ⟨_,le,h⟩ := path
  refine ⟨_,Nat.le_trans le ?_,h⟩
  unfold SATAdapterScan.scanCost SATBankRound.budget
  exact Nat.add_le_add (Nat.mul_le_mul cap (by unfold SATBankRound.price; omega)) (by omega)

end ATL.Complexity.SATWitnessScan
