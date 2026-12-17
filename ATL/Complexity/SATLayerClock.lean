import ATL.Complexity.SATLayerInterface

/-! Time for one complete witness query, including the final equal
round, the return to the requested parent and workspace erasure. -/
namespace ATL.Complexity.SATLayerClock
open Encoding SATLayerTape SATBankTape SATLive SATTableCounter SATChoices
open DecisionLink DecisionSeq TypeElimination.Voting

theorem bound (n r : Nat) (cap : r ≤ 2^(4*n)) :
    SATLayerCheck.budget n r ≤ 2^(28*n+59) := by
  have hn : n ≤ 2^(4*n) :=
    Nat.le_trans (by omega : n ≤ 4*n) (Nat.le_of_lt Nat.lt_two_pow_self)
  have he := Nat.two_pow_pos (4*n)
  have gap (k : Nat) (h : 4*n+5 ≤ k) : 32*2^(4*n) ≤ 2^k := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) h
    rw [Nat.pow_add,Nat.mul_comm] at this
    exact this
  have p : SATLayerSweep.price n r ≤ 2^(20*n+56) := by
    have := gap (20*n+55) (by omega)
    rw [show 20*n+56 = 20*n+55+1 by omega,Nat.pow_succ 2]
    unfold SATLayerSweep.price SATLayerCell.cost
    omega
  have q : SATLayerLoop.price n r ≤ 2^(24*n+57) := by
    have t := Nat.mul_le_mul cap p
    rw [← Nat.pow_add,show 4*n+(20*n+56) = 24*n+56 by omega] at t
    have := gap (24*n+56) (by omega)
    rw [show 24*n+57 = 24*n+56+1 by omega,Nat.pow_succ 2]
    unfold SATLayerLoop.price SATLayerRound.budget
    omega
  have len : r+1 ≤ 2^(4*n+1) := by rw [Nat.pow_succ]; omega
  have t := Nat.mul_le_mul len q
  rw [← Nat.pow_add,show 4*n+1+(24*n+57) = 28*n+58 by omega] at t
  have := gap (28*n+58) (by omega)
  rw [show 28*n+59 = 28*n+58+1 by omega,Nat.pow_succ 2]
  unfold SATLayerCheck.budget SATLayerLoop.budget
  omega

variable (x : FormulaInput) (e : Eventuality x.players x.atoms) (v : Word) (o h : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "Z" => SATMaskTrace.zero (SATTableCounter.dim x)
variable (p d : Word) (i : Fin (rows x v).length)
local notation "R" => List.length (rows x v)
local notation "a" => atRow x p v d
local notation "L" => SATLayerCell.bits x e v

theorem witness (pos : 0 < x.players) (reach : SATBankLoop.Reachable x v)
    (atO : SATSite.At x o (SATWitnessPort.target x e).2)
    (cur : SATLiveChecks.Current x v d p i) :
    let s := SATLayerInterface.clean a
    ∃ t ≤ 2^(28*B+59), ∃ b, Call SATLayerInterface.machine o s t b o s ∧
      (b = true ↔ ∃ k, Eventuality.Witness x.tree e (rows x v) k i) := by
  obtain ⟨_,le,z⟩ := SATLayerInterface.call x e v o p d i pos reach atO cur
  have cap : v.length ≤ 2^(4*B) := by
    rw [show v.length = _ from (SATBankLoop.invariant x reach).1]
    exact Nat.pow_le_pow_right (by decide) (SATEnumerate.capacity x)
  exact ⟨_,Nat.le_trans le (bound _ _ cap),_,z,Eventuality.hasWitness_iff ..⟩

end ATL.Complexity.SATLayerClock
