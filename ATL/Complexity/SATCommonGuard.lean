import ATL.Complexity.SATCommonPairs

/-! Plug rank equality into both guard ports. The indices are constants
of the finite control, independent of the current tape and head. -/
namespace ATL.Complexity.SATCommonGuard
open Encoding SATSlotNode SATSlotSite SATRankOrder SATSlotRule SATSlotScan
open SATSlotCoverage SATCommonVotes SATCommonPairs TypeElimination.Voting
open SATLive SATBankTape DecisionLink

def programs (i j : Nat) : Programs := fun _ sign =>
  SATRankGuard.machine true (if sign then i else j)

def guards (x : FormulaInput) (i j : Nat) : Guards := fun _ l sign =>
  decide ((if sign then i else j) = rank x l)

variable (x : FormulaInput) (i j : Index x)

theorem correct (h : Common x) (z : RootProfile x.tree)
    (a : low x z i) (b : high x z j) : Correct x (guards x i.val j.val) z := by
  intro g l hit k e
  simp only [guards,SATRankIndex.index x l g hit k e,if_true,Bool.false_eq_true,
    if_false,decide_eq_true_eq,← Fin.ext_iff]
  exact ⟨⟨fun eq => eq ▸ a,low_unique x h z i k a⟩,
    ⟨fun eq => eq ▸ b,high_unique x h z j k b⟩⟩

local notation "B" => List.length (encodeFormula x)

theorem ready (m : Nat) (hi : i.val < m) (hj : j.val < m) (v p d : Word) :
    Ready x v p d (programs i.val j.val) (guards x i.val j.val) (SATRankGuard.budget B m) := by
  intro u w _ _ g l hit sign
  obtain ⟨lt,le⟩ := SATLocate.bounds x l (marked x l (legal x l g hit).1)
  exact (SATRankGuard.call x _ _ l (by omega) true (if sign then i.val else j.val)).raise
    (SATRankGuard.monotone _ _ _ (by split <;> omega))

def budget (b m : Nat) := SATBankRound.budget b (2^(4*b))
  (SATSlotMatch.budget b (SATRankGuard.budget b m))

theorem call (h : Common x) (pos : 0 < x.players) (m : Nat)
    (hi : i.val < m) (hj : j.val < m) (v p d : Word) (reach : SATBankLoop.Reachable x v)
    (k : Fin (rows x v).length) (cur : SATLiveChecks.Current x v d p k) :
    let s := SATChildView.clean (atRow x p v d)
    ∃ t ≤ budget B m, Call (SATSlotScan.machine (programs i.val j.val)) (-3) s t
      (tested x (rows x v)[k.val] (rows x v) i j) (-3) s := by
  obtain ⟨digits,a,b⟩ := realize x h i j
  obtain ⟨t,le,path⟩ := SATSlotScan.call x v p d _ _ _ pos reach k cur _
    (correct x i j h _ a b) (ready x i j m hi hj v p d)
  rw [exact_pair x _ _ h _ i j a b] at path
  have cap : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  refine ⟨_,Nat.le_trans le ?_,path⟩
  unfold budget SATBankRound.budget
  exact Nat.add_le_add (Nat.mul_le_mul cap (by unfold SATBankRound.price; omega)) (by omega)

end ATL.Complexity.SATCommonGuard
