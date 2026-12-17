import ATL.Complexity.SATSingleDecision

/-! Read the retained next words in increasing address order. -/
namespace ATL.Complexity.SATRankOrder
open Encoding SATReadRows SATSlotSite SATVirtual SATSlotCoverage SATVoteSlots
open TypeElimination.Voting

def isNext (w : Word) := w.take 3 == nextTag
def block (x : FormulaInput) (i : Nat) :=
  ((group (output x) i).map (key x)).filter isNext
def stream (x : FormulaInput) (n : Nat) := (List.range n).flatMap (block x)
def hit (x : FormulaInput) (i : Nat) := active x i false || active x i true
def rank (x : FormulaInput) (i : Nat) := (stream x i).length

theorem distinct (ws : List Word) (nd : ws.Nodup) : ws.eraseDups = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨h,n⟩ := List.nodup_cons.mp nd
    rw [List.eraseDups_cons,List.filter_eq_self.mpr (by
      intro b hb
      simp; intro e; exact h (e ▸ hb)),ih n]

variable (x : FormulaInput) (i : Nat)

theorem ordered : stream x (encodeFormula x).length = (slots x.tree).map code := by
  have nd := SATRetain.unique x
  rw [← SATReadRows.ordered] at nd
  have eq := SATVoteSlots.ordered x.tree
  rw [← SATReadRows.closure,extract] at eq
  have h : (((recover (output x) (encodeFormula x).length).map (key x)).filter isNext).Nodup :=
    List.pairwise_filter.mpr (nd.imp (fun ne _ _ => ne))
  have final := (distinct _ h).symm.trans eq
  rw [recover,List.map_flatMap,List.filter_flatMap] at final
  exact final

theorem exclusive (h : active x i true = true) : active x i false = false := by
  obtain ⟨m,l⟩ := legal x i true h
  obtain ⟨f,t⟩ := SATSite.atMark (marked x i m)
  rw [t.word] at l
  rw [active,t.word]
  cases f <;> simp [kind,kinds,SATIntervals.payload,putTree,nextTag] at l ⊢

theorem split :
    block x i = (if active x i false then [word x i false] else []) ++
      (if active x i true then [word x i true] else []) := by
  unfold block group variants
  simp only [List.filter_cons,List.filter_nil]
  cases a : rowAt (output x) i .plain <;> cases b : rowAt (output x) i .negative <;>
    cases c : rowAt (output x) i .step <;> cases d : rowAt (output x) i .negStep <;>
    simp [active,word,kind,a,c,isNext,key,render,nextTag,notTag,List.filter_cons] <;>
    split <;> rfl

end ATL.Complexity.SATRankOrder
