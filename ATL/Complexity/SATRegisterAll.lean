import ATL.Complexity.SATRegisterVisit

/-! Quantify over all slots with one controller. The first miss
terminates the loop even when the slot list is empty. A failed
visitor exits at a source cell, so cleanup can distinguish the exits. -/
namespace ATL.Complexity.SATRegisterAll
open Encoding SATCanvas SATChildView SATRegisterAddress SATRegisterCursor
open SATRegisterEqual SATRegisterVisit SATSlotCoverage SATSlotLogic DecisionLink DecisionSeq
open TypeElimination.Voting

def cycle (M : Test) := DecisionCycle.loop (stop SATChildView.width true) (SATRegisterVisit.step M)
def machine (M : Test) : Test := ⟨_,follow reset (follow (cycle M) SATRegisterCursor.close)⟩
def clock (n c : Nat) := 8+(n+1)*price n c+(3*n+20)

variable (x : FormulaInput) (a b : Ink) (M : Test) (f : Index x → Bool) (C : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "T" => input x a b

theorem run (h : Visits x a b M f C) (js : List (Index x)) (k : Nat)
    (tail : (List.finRange m).drop k = js) (len : k+js.length = m) :
    ∃ t ≤ (js.length+1)*price B C, ∃ l : Int, -3 ≤ l ∧ l < B ∧ ∃ r ≤ m,
      decide (l = -3) = js.all f ∧ Call (cycle M) (-3) (T k) t true l (T r) := by
  induction js generalizing k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    obtain ⟨_,ht,p⟩ := absent x a b k (by omega)
    refine ⟨_,?_,(-3),by omega,by omega,k,by omega,rfl,
      DecisionCycle.done (stopped _ _ true) (fail (follow M.2 bump) p)⟩
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]; unfold price; omega
  | cons j js ih =>
    rw [List.length_cons] at len
    have first : (List.finRange m)[k]? = some j := by rw [← List.head?_drop,tail]; rfl
    have eq : j.val = k := by
      obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp first
      rw [← e]; simp
    have rest := congrArg List.tail tail
    rw [List.tail_drop,List.tail_cons] at rest
    obtain ⟨_,ht,l,lo,hi,no,yes,p⟩ := visit x a b M f C h j
    rw [eq] at p
    rw [List.length_cons,Nat.succ_mul,List.all_cons]
    cases v : f j <;> rw [v] at p
    · exact ⟨_,by omega,l,lo,hi,k,by omega,by simp [no v],DecisionCycle.done (stopped _ _ true) p⟩
    · rw [yes v] at p
      obtain ⟨_,hu,y,low,high,r,hr,e,q⟩ := ih (k+1) rest (by omega)
      exact ⟨_,by omega,y,low,high,r,hr,by simpa using e,DecisionCycle.again (stopped _ _ true) p q⟩

theorem call (h : Visits x a b M f C) :
    Runs (machine M) (-3) (SATRegisterTape.tape x a b SATPins.empty)
      ((List.finRange m).all f) (clock B C) := by
  obtain ⟨_,ht,l,lo,hi,r,hr,e,p⟩ := run x a b M f C h (List.finRange m) 0 rfl (by simp)
  have cap := capacity x
  obtain ⟨_,hu,q⟩ := SATRegisterCursor.finish x a b l lo hi r (by omega)
  rw [e] at q
  rw [List.length_finRange] at ht
  have bound := Nat.le_trans ht (Nat.mul_le_mul_right _ (by omega : m+1 ≤ B+1))
  exact ⟨_,by unfold clock; omega,pass (start x a b) (pass p q)⟩

end ATL.Complexity.SATRegisterAll
