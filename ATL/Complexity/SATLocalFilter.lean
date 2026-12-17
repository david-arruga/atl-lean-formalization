import ATL.Complexity.SATLocalSweep

/-! Repeated occurrences do not change a conjunction. The physical
sweep can therefore check source expansions directly, while the
reference filter visits each distinct closure word once. -/
namespace ATL.Complexity.SATLocalFilter
open Encoding SATCanvas SATIntervals SATLocalRead SATLocalSweep SATQueryLogic
open SATObligation SATRowScan SATCandidateTable TypeElimination

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

theorem agree (a : Ink) :
    (SATIndex.positions x).reverse.all (SATLocalNode.accepts x a) =
      valid (rules x.players x.atoms ((closure x.tree).map payload)) (SATQuerySweep.words x a) := by
  let f := fun o : Option (InputFormula x.players x.atoms) =>
    match o with
    | none => false
    | some t => SATLocalCases.checks x a t
  have eq := congrArg (fun xs => xs.all f) (preorder_at x)
  simp only [List.all_map] at eq
  have rev : (SATIndex.positions x).reverse.all (SATLocalNode.accepts x a) =
      (SATIndex.positions x).all (SATLocalNode.accepts x a) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true]
  rw [rev]
  refine Eq.trans eq ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true,f,SATLocalCases.checks,closure_preorder,valid,rules,
    List.mem_flatMap,result,decoded,has]
  grind

theorem call (pos : 0 < x.players) (w : Word) (a : Ink) (len : w.length = SATTableCounter.dim x) :
    Tests machine (-3) (SATTableCounter.frame x w a)
      (keep x.players x.atoms (SATRowInterface.expand (SATReadRows.output x) B) w) (budget B) := by
  have v := SATLocalSweep.call x (SATMembership.ink x w a) pos
  rw [agree,home,SATQueryTape.clean,SATMembership.selected a w len,SATChoices.transfer] at v
  rw [SATRowInterface.expands]
  exact v

theorem bound (n : Nat) : budget n ≤ 8400*(n+5)^7 := by
  have a := SATMembership.bound n
  have b : 5*(n+5)^5 ≤ (n+5)^6 := by
    rw [Nat.pow_succ (n+5) 5,Nat.mul_comm 5]
    exact Nat.mul_le_mul_left _ (by omega)
  have low : 5*(n+5) ≤ (n+5)^6 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have h : cost n ≤ 8300*(n+5)^6 := by
    unfold cost price SATEnd.budget
    omega
  have full : n*cost n ≤ 8300*(n+5)^7 := by
    rw [Nat.pow_succ (n+5) 6,← Nat.mul_assoc,Nat.mul_comm n]
    exact Nat.mul_le_mul h (by omega)
  have le : (n+5)^6 ≤ (n+5)^7 := Nat.pow_le_pow_right (by omega) (by decide)
  unfold budget
  omega

end ATL.Complexity.SATLocalFilter
