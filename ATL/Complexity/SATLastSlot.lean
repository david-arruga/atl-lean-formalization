import ATL.Complexity.SATRegisterClock

/-! A backward search from the payload end supplies a common reference
slot. The search uses only the parent, preserving arbitrary child pins. -/
namespace ATL.Complexity.SATLastSlot
open Encoding SATCanvas SATRegisterAddress SATRegisterTape SATRankOrder SATSlotCoverage
open SATSlotSite SATQueryTape SATLocalRead DecisionLink DecisionSeq TypeElimination.Voting

def seek := follow SATRegisterFind.travel previous
def cost (n : Nat) := n+4+SATRankPrevious.budget n
variable (x : FormulaInput) (a b : Ink) (p : SATPins.Pins)
local notation "B" => List.length (encodeFormula x)
local notation "m" => List.length (slots x.tree)
local notation "s" => SATRegisterTape.tape x a b p

def last (h : 0 < m) : Index x := ⟨m-1,by omega⟩

theorem search :
    ∃ t ≤ cost B, ∃ l y, Call seek (-3) s t y l s ∧ SATRankPrevious.Post x B l y := by
  have go : Call SATLocalSweep.travel (-3) (home x a) (B+4) true B (home x a) :=
    SATQueryTape.call x a (SATRoute.onData_call x SATPins.empty SATPins.empty (SATMarkSweep.travel x))
  obtain ⟨_,ht,l,y,q,h⟩ := SATRankPrevious.call x a B (Nat.le_refl _)
  exact ⟨_,Nat.add_le_add_left ht _,l,y,pass (SATChildQueries.parent (stack x b p) go)
    (SATChildQueries.parent (stack x b p) q),h⟩

theorem found (h : 0 < m) :
    ∃ t ≤ cost B, ∃ i g, Address x (last x h) i g ∧ Call seek (-3) s t true i s := by
  obtain ⟨t,ht,l,y,q,r⟩ := search x a b p
  have total := SATRankIndex.total x
  cases y
  · obtain ⟨_,z⟩ := r
    omega
  obtain ⟨i,rfl,lt,hitI,e⟩ := r
  have one (g : Bool) (en : active x i g = true) : Address x (last x h) i g := by
    obtain ⟨k,eq⟩ := present x i g en
    have := SATRankIndex.index x i g en k eq
    have same : k = last x h := Fin.ext (by unfold last; simp only; omega)
    exact ⟨lt,en,same ▸ eq⟩
  rcases Bool.or_eq_true_iff.mp hitI with v|v <;> exact ⟨t,ht,i,_,one _ v,q⟩

def any : SATSlotLogic.Test := ⟨_,BooleanLink.machine (fun y _ => y) seek SATRankReturn.rewind⟩

theorem exists_call :
    SATSlotLogic.Runs any (-3) s (decide (0 < m)) (cost B+B+4) := by
  obtain ⟨t,ht,l,y,q,r⟩ := search x a b p
  have total := SATRankIndex.total x
  have spec : -3 ≤ l ∧ l < B ∧ decide (0 < m) = y := by
    cases y
    · obtain ⟨rfl,z⟩ := r
      have := capacity x
      exact ⟨by omega,by omega,decide_eq_false (by omega)⟩
    · obtain ⟨i,rfl,lt,_,e⟩ := r
      exact ⟨by omega,by omega,decide_eq_true (by omega)⟩
  rw [spec.2.2]
  have back := SATChildQueries.parent (stack x b p) (SATLocalSweep.restore x a l spec.1 spec.2.1)
  exact ⟨_,by omega,BooleanLink.call (fun y _ => y) q back⟩

end ATL.Complexity.SATLastSlot
