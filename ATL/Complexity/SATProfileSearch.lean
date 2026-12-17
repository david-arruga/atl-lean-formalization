import ATL.Complexity.SATProfileGuard

/-! Physical enumeration with local digit decoding. Only the visitor
contract remains for this loop on a prepared context and size tracks. -/
namespace ATL.Complexity.SATProfileSearch
open Encoding SATIntervals SATProfileStrip SATProfileLoop SATProfileWorkspace
open TypeElimination.Voting DecisionLink

variable (x : FormulaInput) (p : SATSlotRule.Row x) (rs : List (SATSlotRule.Row x))
local notation "n" => x.players
local notation "m" => List.length (slots x.tree)
local notation "w" => (m+m)
local notation "N" => (w+1)^n

def test (ds : List Nat) :=
  if m = 0 then rs.head?.isSome else
    rs.any fun u => SATVoteMatch.run m ((slots x.tree).map SATVoteSlots.code)
      (p.map payload) (u.map payload) (SATProfileGuard.votes n m ds)

theorem one (hm : 0 < m) (d : RootDigits x.tree) :
    test x p rs (SATVoteDigits.values d) =
      (chooseSuccessor x.tree p (SATProfileDirect.direct hm d) rs).isSome := by
  rw [test,if_neg (by omega),SATProfileGuard.decode hm d,chooseSuccessor,List.isSome_find?]
  congr 1
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simpa only [List.length_map] using
    SATVoteMatch.exact_match x.tree p u (SATProfileDirect.direct hm d)

theorem agrees : ((List.finRange N).all fun i => test x p rs (code w n i.val)) =
    survivesNext x.tree p rs := by
  apply Bool.eq_iff_iff.mpr
  by_cases hm : 0 < m
  · rw [SATProfileDirect.all_digits x p rs hm]
    simp only [List.all_eq_true,List.mem_finRange,true_implies,profile,one x p rs hm]
    constructor
    · intro h d
      simpa only [MoveTable.profile_index] using h (MoveTable.childIndex d)
    · intro h i
      exact h _
  · rw [survivesNext_iff]
    have z : m = 0 := by omega
    simp only [List.all_eq_true,List.mem_finRange,true_implies,test,if_pos z,
      selectChild,dif_neg hm]
    exact ⟨fun h _ => h ⟨0,Nat.pow_pos (by omega)⟩,
      fun h _ => h (fun _ => ⟨0,by omega⟩)⟩

theorem call {a q : Nat} (M : Machine q (SATProfileWorkspace.width a)) (s : Tape a) (C : Nat)
    (h : Visits M s w n C (test x p rs)) :
    ∃ t ≤ clock w n C, Call (run M) 0 (start s n w) t (survivesNext x.tree p rs)
      0 (start s n w) := by
  rw [← agrees]
  exact SATProfileLoop.call M s w n C _ h

end ATL.Complexity.SATProfileSearch
