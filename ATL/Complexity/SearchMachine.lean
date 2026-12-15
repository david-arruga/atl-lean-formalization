import ATL.Complexity.SearchTape

/-! A complete eager predecessor search on a prepared row. There are
no parameters for the game, mask, target or fuel in the control. -/
namespace ATL.Complexity.SearchMachine
open Encoding MenuLayout MenuSweep MenuOrdinal SearchTape DecisionLink MaskRound FoldExecution

abbrev inner := FoldState.machine test (PairAdvance.advance true) (· && ·) true
abbrev machine := FoldState.machine inner (PairAdvance.advance false) (· || ·) false

def replyCost (D E : Nat) := E*(2*D+2+(2*E+6)+(2*D+3)+2)
def cost (D E : Nat) := E*(replyCost D E+(2*D+3)+2)

variable {k : Nat} {d : Menus k} {c : Fin k → Bool}
  (a : Setup d c) (f : Nat → Bool) {fuel : Nat}

theorem replies (enough : entries d ≤ fuel) {ds : Digits} (x : Ready d ds) :
    ∃ t ≤ replyCost (width d) (entries d), Call inner (head a) (outer a f ds) t
      (CounterSearch.replies d c f fuel ds).1 (head a) (outer a f ds) := by
  have round : Round test (PairAdvance.advance true) d (head a)
      (atPair a f ds) (moved a f ds)
      (fun es j => !DigitAgreement.check (DigitAgreement.mask c) ds es || f j)
      (2*width d+2+(2*entries d+6)) (2*width d+3) := by
    refine ⟨fun es y => ?_,fun es y => reply a f ds y⟩
    exact ⟨_,by have := (bound y).2.1; omega,visit a f x y⟩
  exact run conjunction round fuel enough

theorem candidates (enough : entries d ≤ fuel) :
    ∃ t ≤ cost (width d) (entries d), Call machine (head a) (outer a f (fresh d)) t
      (CounterSearch.candidates d c f fuel).1 (head a) (outer a f (fresh d)) := by
  have round : Round inner (PairAdvance.advance false) d (head a)
      (outer a f) (outer a f) (fun ds _ => (CounterSearch.replies d c f fuel ds).1)
      (replyCost (width d) (entries d)) (2*width d+3) :=
    ⟨fun _ h => replies a f enough h,fun _ h => candidate a f h⟩
  exact run disjunction round fuel enough

theorem search :
    ∃ t ≤ cost (width d) (entries d), Call machine (head a) (outer a f (fresh d)) t
      (RankPredecessor.search d c f) (head a) (outer a f (fresh d)) := by
  have p := candidates a f (Nat.le_refl (entries d))
  rw [CounterSearch.outer _ _ _ _ (Nat.le_refl _)] at p
  exact p

end ATL.Complexity.SearchMachine
