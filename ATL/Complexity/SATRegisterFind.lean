import ATL.Complexity.SATRegisterWrite

/-! A reverse search for a variable slot. A miss returns at −3, and a
hit returns on a retained descriptor with the requested index. -/
namespace ATL.Complexity.SATRegisterFind
open Encoding SATCanvas SATRankOrder SATRegisterTape SATRegisterPins SATRegisterEqual
open DecisionLink DecisionSeq DecisionCycle SATLocalRead SATQueryTape

def search := loop previous (SATSlotLogic.invert machine).2
def travel := TrackProduct.lift SATChildQueries.reverseView SATLocalSweep.travel
def locate := follow travel search
def price (b : Nat) := SATRankPrevious.budget b + budget b + 2
def cost (b : Nat) := b+4+(b+1)*price b

variable (x : FormulaInput) (a b : Ink) (k : Nat)
local notation "B" => List.length (encodeFormula x)
local notation "s" => input x a b k

def Post (j : Nat) (l : Int) :=
  if k < rank x j then ∃ u : Nat, l = u ∧ u < j ∧ hit x u = true ∧ rank x u = k
  else l = -3

theorem run (n j : Nat) (h : rank x j = n) (le : j ≤ B) :
    ∃ t ≤ (n+1)*price B, ∃ l, Call search j s t (decide (k < rank x j)) l s ∧ Post x k j l := by
  induction n generalizing j with
  | zero | succ n ih =>
    obtain ⟨_,ht,l,y,p,post⟩ := SATRankPrevious.call x a j le
    have q := SATChildQueries.parent (stack x b (target (some k))) p
    rw [Nat.succ_mul]
    cases y
    · obtain ⟨rfl,z⟩ := post
      simp only [Post,z,Nat.not_lt_zero,if_false,decide_false]
      exact ⟨_,by unfold price; omega,_,DecisionCycle.reject _ q,rfl⟩
    · obtain ⟨u,rfl,lt,hitU,r⟩ := post
      first
      | omega
      | obtain ⟨_,hu,m⟩ := (SATRegisterEqual.call x a b u k (by omega)).invert
        by_cases e : k = rank x u
        · rw [decide_eq_true e,Bool.not_true] at m
          simp only [Post,show k < rank x j by omega,if_true,decide_true]
          exact ⟨_,by unfold price; omega,_,DecisionCycle.done q m,u,rfl,lt,hitU,e.symm⟩
        · rw [decide_eq_false e,Bool.not_false] at m
          obtain ⟨_,hv,z,path,ok⟩ := ih u (by omega) (by omega)
          have eq : (k < rank x j) = (k < rank x u) := propext (by omega)
          simp only [Post,eq]
          refine ⟨_,?_,_,DecisionCycle.again q m path,?_⟩
          · unfold price at hv ⊢; omega
          · unfold Post at ok
            split <;> rename_i cond
            · rw [if_pos cond] at ok
              obtain ⟨w,hw,low,yes,v⟩ := ok
              exact ⟨w,hw,by omega,yes,v⟩
            · rwa [if_neg cond] at ok

theorem call :
    ∃ t ≤ cost B, ∃ l, Call locate (-3) s t (decide (k < rank x B)) l s ∧ Post x k B l := by
  have go : Call SATLocalSweep.travel (-3) (home x a) (B+4) true B (home x a) :=
    SATQueryTape.call x a (SATRoute.onData_call x SATPins.empty SATPins.empty (SATMarkSweep.travel x))
  obtain ⟨_,ht,l,p,h⟩ := run x a b k (rank x B) B rfl (Nat.le_refl _)
  have cap := Nat.le_trans ht (Nat.mul_le_mul_right _ (Nat.succ_le_succ (SATRegisterLoop.fits x B)))
  exact ⟨_,Nat.add_le_add (Nat.le_refl _) cap,l,pass (SATChildQueries.parent _ go) p,h⟩

end ATL.Complexity.SATRegisterFind
