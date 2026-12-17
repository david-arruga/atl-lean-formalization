import ATL.Complexity.SATSlotCoverage

/-! On typed rows, opposite labels are complements. This handles
a negated body without introducing a fresh double negation. -/
namespace ATL.Complexity.SATSlotRule
open Encoding SATSlotSite SATSlotCoverage SATIntervals SATVoteSlots
open TypeElimination TypeElimination.Voting

abbrev Guards := Bool → Nat → Bool → Bool
def rule (p n a b : Bool) := (!(p && a) || b) && (!(n && !a) || !b)
def check (x : FormulaInput) (P Q : List Word) (G : Guards) (g : Bool) (i : Nat) :=
  !active x i g || rule (G g i true) (G g i false)
    (decide (word x i g ∈ P)) (decide (body x.players (word x i g) ∈ Q))

variable (x : FormulaInput) (G : Guards) (v : RootProfile x.tree)
def Correct := ∀ g i, active x i g = true → ∀ j : Index x, word x i g = request x j →
  (G g i true = true ↔ ∀ a : Fin x.players, (ownerOf x.tree j)[a.val] = true → v a = .inl j) ∧
  (G g i false = true ↔ negativeMatch (ownerOf x.tree) v j)

abbrev Row (x : FormulaInput) := List (InputFormula x.players x.atoms)
variable (P Q : Row x) (hp : IsType x.tree (· ∈ P)) (hq : IsType x.tree (· ∈ Q))
    (ok : Correct x G v)
include hp hq ok

theorem entry (g : Bool) (i : Nat) (h : active x i g = true)
    (j : Index x) (e : word x i g = request x j) :
    check x (P.map payload) (Q.map payload) G g i = true ↔
      SATVoteMatch.test ((slots x.tree).map code) (P.map payload) (Q.map payload)
        (SATVoteDecode.raw v) j.val = true := by
  rw [SATVoteMatch.entry]
  have mem := (mem_slots x.tree (slots x.tree)[j.val].1 (slots x.tree)[j.val].2).mp
    (List.getElem_mem (l := slots x.tree) j.isLt)
  have sub := closure_closed x.tree _ mem (slots x.tree)[j.val].2 (by simp [obligations])
  have neg := opposite_label hp mem
  simp only [opposite] at neg
  have inv := opposite_label hq sub
  obtain ⟨a,b⟩ := ok g i h j e
  simp only [check,h,e,request,(fields _).2]
  simp only [code,SATVoteMatch.member,rule,
    Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
  unfold ownerOf at a
  grind

theorem agreement :
    (((SATIndex.positions x).reverse.all (check x (P.map payload) (Q.map payload) G false)) &&
      ((SATIndex.positions x).reverse.all (check x (P.map payload) (Q.map payload) G true))) =
       decide (Matches x.tree P Q v) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← SATVoteMatch.exact_match,List.length_map]
  simp only [SATVoteMatch.run,Bool.and_eq_true,List.all_eq_true,List.mem_reverse,
    List.mem_finRange,true_implies]
  constructor
  · intro both j
    obtain ⟨i,m,g,h,e⟩ := cover x j
    apply (entry x G v P Q hp hq ok g i h j e).mp
    cases g
    · exact both.1 i m
    · exact both.2 i m
  · intro all
    have one (g : Bool) (i : Nat) :
        check x (P.map payload) (Q.map payload) G g i = true := by
      by_cases h : active x i g = true
      · obtain ⟨j,e⟩ := present x i g h
        exact (entry x G v P Q hp hq ok g i h j e).mpr (all j)
      · simp [check,h]
    exact ⟨fun i _ => one false i,fun i _ => one true i⟩

end ATL.Complexity.SATSlotRule
