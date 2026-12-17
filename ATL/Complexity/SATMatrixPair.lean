import ATL.Complexity.SATMatrixScan

/-! The two signs consult independent pins throughout a complete
live-child search. Neither slot index is part of the program. -/
namespace ATL.Complexity.SATMatrixPair
open Encoding SATCanvas SATMatrixTape SATMatrixLogic SATSlotCoverage SATCommonVotes
open SATCommonPairs SATLive SATBankTape TypeElimination.Voting

def programs : SATMatrixNode.Programs := fun _ sign => compareAt sign
def machine : Test := ⟨_,SATMatrixScan.machine programs⟩
def budget (n : Nat) := SATBankRound.budget n (2^(4*n))
  (SATMatrixMatch.budget n (SATRegisterEqual.budget n))

variable (x : FormulaInput) (a b : Ink) (i j : Index x)
local notation "B" => List.length (encodeFormula x)
local notation "T" => SATRegisterEqual.input x a b
local notation "R" => save (T i.val) (T j.val)

theorem ready (v p d : Word) :
    SATMatrixScan.Ready x v R p d programs (SATCommonGuard.guards x i.val j.val)
      (SATRegisterEqual.budget B) := by
  intro u w _ _ g l hit sign
  obtain ⟨lt,le⟩ := SATLocate.bounds x l
    (SATSlotSite.marked x l (SATSlotSite.legal x l g hit).1)
  exact compare_call sign x a b i.val j.val l (by omega) _

theorem call (h : Common x) (pos : 0 < x.players) (v p d : Word)
    (reach : SATBankLoop.Reachable x v) (k : Fin (rows x v).length)
    (cur : SATLiveChecks.Current x v d p k) :
    Runs machine (-3) (SATMatrixTape.board R (SATChildView.clean (atRow x p v d)))
      (tested x (rows x v)[k.val] (rows x v) i j) (budget B) := by
  obtain ⟨digits,u,w⟩ := realize x h i j
  obtain ⟨t,le,path⟩ := SATMatrixScan.call x v R p d _ _ _ pos reach k cur _
    (SATCommonGuard.correct x i j h _ u w) (ready x a b i j v p d)
  rw [exact_pair x _ _ h _ i j u w] at path
  have cap : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  refine ⟨_,Nat.le_trans le ?_,path⟩
  unfold budget SATBankRound.budget
  exact Nat.add_le_add (Nat.mul_le_mul cap (by unfold SATBankRound.price; omega)) (by omega)

end ATL.Complexity.SATMatrixPair
