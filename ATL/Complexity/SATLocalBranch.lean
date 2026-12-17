import ATL.Complexity.SATLocalRead

/-! Conditional dispatch for restoring tests. Both guard evaluations
are charged. The unselected branch has no proof obligation. -/
namespace ATL.Complexity.SATLocalBranch
open SATQueryLogic SATQueryTape SATCanvas DecisionLink DecisionSeq

def implies (G M : Proc) := invert (seq G (invert M))
def choose (G M N : Proc) := seq (implies G M) (implies (invert G) N)

variable {G M N : Proc} {i : Int} {s : Tape space} {b c : Bool} {t u : Nat}

theorem skip (M : Proc) (h : Tests G i s false t) : Tests (implies G M) i s true t := by
  obtain ⟨_,le,p⟩ := h
  have v : Tests (seq G (invert M)) i s false t := ⟨_,le,fail _ p⟩
  exact v.invert

theorem take (g : Tests G i s true t) (h : Tests M i s b u) :
    Tests (implies G M) i s b (t+u) := by
  have a := (g.seq h.invert).invert
  rw [Bool.true_and,Bool.not_not] at a
  exact a

theorem branch (g : Tests G i s b t) (h : Tests (if b then M else N) i s c u) :
    Tests (choose G M N) i s c (2*t+u) := by
  cases b with
  | false =>
    have a := (skip M g).seq (take g.invert h)
    rw [Bool.true_and] at a
    exact a.raise (by omega)
  | true =>
    have a := (take g h).seq (skip N g.invert)
    rw [Bool.and_true] at a
    exact a.raise (by omega)

end ATL.Complexity.SATLocalBranch
