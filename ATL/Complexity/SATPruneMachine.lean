import ATL.Complexity.SATRootProbe

/-! Composition from binary input, conditional only on a restoring
implementation of the per-live-row test on reachable vectors. -/
namespace ATL.Complexity.SATPruneMachine
open Encoding SATCanvas SATLive SATTableCounter SATBankRound SATIteration
open DecisionLink DecisionSeq

def accept := SATBankRound.machine SATRootProbe.machine
def finish (b r : Nat) := SATBankRound.budget b r (2*b+7)

theorem acceptance (x : FormulaInput) (v : Word) (ok : Fits x v) :
    ∃ t ≤ finish (encodeFormula x).length (2^(dim x)),
      Call accept (-3) (ready x v) t (accepts x v) (-3) (ready x (SATRootSlot.result x v)) := by
  rw [← SATRootSlot.accepts x v ok]
  unfold finish
  rw [← (show v.length = _ from ok)]
  apply SATBankRound.call _ _ _ _ _ _ (SATRootSlot.dead x v ok) (SATRootSlot.length x v ok) ok
  intro u w _ e live
  rw [SATRootSlot.address x v live e,Option.getD_some]
  exact SATRootProbe.call x w (SATSnapshot.bank v u) (SATChoices.width (List.mem_of_getElem? e))

variable {m : Nat} (M : Machine m space)
def solve := follow (SATBankLoop.machine M) accept
def machine := follow SATBuildTypes.machine (SATCounterLayout.convert (solve M))
def cost (b r c : Nat) := SATBankLoop.budget b r c + finish b r

theorem solve_call (x : FormulaInput) (pos : 0 < x.players) (C : Nat)
    (test : SATBankLoop.Checks x M C) :
    ∃ t ≤ cost (encodeFormula x).length (2^(dim x)) C,
      Call (solve M) (-3) (ready x (SATTypeLoop.flags x)) t x.sat (-3)
        (ready x (SATRootSlot.result x (SATIteration.final x))) := by
  obtain ⟨_,le,p⟩ := SATBankLoop.call x M C test
  have ok : Fits x (SATIteration.final x) := by
    rw [Fits,SATIteration.final,SATIteration.width,SATTypeRead.length]
  obtain ⟨_,ht,q⟩ := acceptance x _ ok
  rw [SATIteration.decision x pos] at q
  exact ⟨_,Nat.add_le_add le ht,pass p q⟩

theorem monotone (b c r s : Nat) (le : r ≤ s) : cost b r c ≤ cost b s c := by
  have aux (n : Nat) : budget b r n ≤ budget b s n := by
    unfold budget
    exact Nat.add_le_add (Nat.mul_le_mul le (by unfold price; omega)) (by omega)
  unfold cost SATBankLoop.budget SATBankLoop.price finish
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) (Nat.add_le_add_right (aux c) _)) (aux _)

def Implements (T : Nat → Nat) := ∀ x : FormulaInput, 0 < x.players →
  SATBankLoop.Checks x M (T (encodeFormula x).length)

def time (T : Nat → Nat) (b : Nat) := 2^(11*b+36) + cost b (2^(4*b)) (T b)

theorem compose (T : Nat → Nat) (h : Implements M T) :
    (machine M).DecidesWithin SATInput.language (time T) := by
  apply SATBuildTypes.compose (N := SATCounterLayout.convert (solve M))
    (T := fun b => cost b (2^(4*b)) (T b))
  intro x pos
  obtain ⟨_,le,p⟩ := solve_call M x pos _ (h x pos)
  have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (SATEnumerate.capacity x)
  exact ⟨_,Nat.le_trans le (monotone _ _ _ _ bound),_,_,SATCounterLayout.call p⟩

end ATL.Complexity.SATPruneMachine
