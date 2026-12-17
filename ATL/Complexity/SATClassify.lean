import ATL.Complexity.SATRepresentatives

/-! Polynomial cost of classifying all original constructor occurrences.
The closure readback theorem specifies the data available at the exit.
Emission and duplicate removal across generated words remain separate. -/
namespace ATL.Complexity.SATClassify
open Encoding SATDistinct SATRepresentatives DecisionLink DecisionSeq

theorem earlier_bound (n : Nat) : SATEarlier.cost n ≤ 86*(n+5)^5 := by
  have h : (n+5)^2 ≤ (n+5)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have low : 5*(n+5) ≤ (n+5)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold SATEarlier.cost SATTrial.budget SATCompare.budget
  omega

theorem node_bound (n : Nat) : SATFlags.price n ≤ 87*(n+5)^6 := by
  have h : (n+1)*SATEarlier.cost n ≤ 86*(n+5)^6 := by
    rw [Nat.pow_succ (n+5) 5,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul (earlier_bound n) (by omega)
  have le : 5*(n+5) ≤ (n+5)^6 := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 6))
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold SATFlags.price SATFresh.budget
  omega

theorem bound (n : Nat) : budget n ≤ 91*(n+5)^7 := by
  have h : (n+1)*SATFlags.price n ≤ 87*(n+5)^7 := by
    rw [Nat.pow_succ (n+5) 6,← Nat.mul_assoc,Nat.mul_comm (n+1)]
    exact Nat.mul_le_mul (node_bound n) (by omega)
  have low : 25*(n+5)^5 ≤ (n+5)^7 := by
    rw [show 7 = 2+5 by rfl,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 5 ≤ n+5) 2)
  unfold budget SATPrepare.budget
  omega

theorem complete (w : Word) :
    ∃ t ≤ 91*(w.length+5)^7, machine.FirstHalt w t (SATInput.parse w).isSome ∧
      ∀ x, SATInput.parse w = some x →
        let c := machine.run w t
        c.head = -3 ∧ original c.tape = SATIndex.result x ∧
          recover c.tape w.length = (TypeElimination.closure x.tree).map SATIntervals.payload := by
  obtain ⟨t,le,halt,post⟩ := SATDistinct.complete w
  refine ⟨_,Nat.le_trans le (bound _),halt,?_⟩
  intro x h
  obtain ⟨head,tape,_⟩ := post x h
  dsimp only
  rw [tape,restore]
  obtain ⟨rfl,_⟩ := (SATInput.parse_iff ..).mp h
  exact ⟨head,rfl,recover_eq x⟩

def Solves {n : Nat} (N : Machine n SATFlags.space) (T : Nat → Nat) : Prop :=
  ∀ x : FormulaInput, 0 < x.players →
    ∃ t ≤ T (encodeFormula x).length, ∃ l v, Call N (-3) (output x) t x.sat l v

theorem compose {n : Nat} {N : Machine n SATFlags.space} {T : Nat → Nat} (h : Solves N T) :
    (follow machine N).DecidesWithin SATInput.language (fun b => 91*(b+5)^7 + T b) := by
  intro w
  obtain ⟨t,le,l,v,path,post⟩ := SATDistinct.run w
  have cap := Nat.le_trans le (bound _)
  suffices ∃ d ≤ 91*(w.length+5)^7 + T w.length,
      (follow machine N).FirstHalt w d (suppliedSAT w) by
    obtain ⟨d,time,halt⟩ := this
    exact ⟨d,time,_,halt,suppliedSAT_iff w⟩
  cases e : SATInput.parse w with
  | none =>
    rw [e] at path
    rw [SATInput.rejected e]
    exact ⟨t,Nat.le_trans cap (Nat.le_add_right ..),(initial (fail N path)).1⟩
  | some x =>
    obtain ⟨rfl,rfl⟩ := post x e
    rw [e] at path
    obtain ⟨rfl,pos⟩ := (SATInput.parse_iff ..).mp e
    obtain ⟨u,hu,_,_,tail⟩ := h x pos
    rw [suppliedSAT,onFormula_encode]
    exact ⟨_,Nat.add_le_add cap hu,(initial (pass path tail)).1⟩

end ATL.Complexity.SATClassify
