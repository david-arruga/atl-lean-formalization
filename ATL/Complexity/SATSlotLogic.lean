import ATL.Complexity.SATSlotRule

/-! Restoring Boolean tests on a pair of rows. -/
namespace ATL.Complexity.SATSlotLogic
open SATChildView DecisionLink DecisionSeq SATCanvas
abbrev Test := Σ n, Machine n SATChildView.width
def Runs (M : Test) (i : Int) (s : Tape SATChildView.width) (b : Bool) (C : Nat) :=
  ∃ t ≤ C, Call M.2 i s t b i s
def combine (f : Bool → Bool → Bool) (M N : Test) : Test :=
  ⟨_,BooleanLink.machine f M.2 N.2⟩
def invert (M : Test) : Test := ⟨_,SATChildAny.invert M.2⟩
def implies (M N : Test) : Test := invert ⟨_,follow M.2 (invert N).2⟩
def parent (M : SATQueryTape.Proc) : Test := ⟨_,TrackProduct.lift SATChildQueries.reverseView M.2⟩
def child (M : SATQueryTape.Proc) : Test := ⟨_,TrackProduct.lift view M.2⟩

variable {M N : Test} {i : Int} {s : Tape SATChildView.width} {b c : Bool} {t u : Nat}

theorem Runs.raise (h : Runs M i s b t) (le : t ≤ u) : Runs M i s b u := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,Nat.le_trans ht le,p⟩

theorem Runs.combine (f : Bool → Bool → Bool) (h : Runs M i s b t) (k : Runs N i s c u) :
    Runs (SATSlotLogic.combine f M N) i s (f b c) (t+u) := by
  obtain ⟨_,ht,p⟩ := h
  obtain ⟨_,hu,q⟩ := k
  exact ⟨_,Nat.add_le_add ht hu,BooleanLink.call f p q⟩

theorem Runs.invert (h : Runs M i s b t) : Runs (SATSlotLogic.invert M) i s (!b) t := by
  obtain ⟨k,le,p⟩ := h
  exact ⟨k,le,PaintLink.call (fun y => stop SATChildView.width (!y)) p (stopped ..)⟩

theorem guard (h : Runs M i s b t) (k : b = true → Runs N i s c u) :
    Runs (implies M N) i s (!b || c) (t+u) := by
  have a : Runs ⟨_,follow M.2 (invert N).2⟩ i s (b && !c) (t+u) := by
    obtain ⟨_,ht,p⟩ := h
    cases b
    · exact ⟨_,by omega,fail _ p⟩
    · obtain ⟨_,hu,q⟩ := (k rfl).invert
      exact ⟨_,Nat.add_le_add ht hu,pass p q⟩
  simpa [implies] using a.invert

variable {A : SATQueryTape.Proc} {r : Tape space}

theorem left (a : Tape space) (h : SATQueryLogic.Tests A i r b t) :
    Runs (parent A) i (pairTape r a) b t := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,ht,SATChildQueries.parent a p⟩

theorem right (a : Tape space) (h : SATQueryLogic.Tests A i r b t) :
    Runs (child A) i (pairTape a r) b t := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,ht,TrackProduct.call view a p⟩

end ATL.Complexity.SATSlotLogic
