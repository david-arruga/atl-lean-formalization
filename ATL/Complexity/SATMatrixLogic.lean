import ATL.Complexity.SATMatrixTape

/-! Restoring Boolean tests on a pair of rows. -/
namespace ATL.Complexity.SATMatrixLogic
open SATMatrixTape DecisionLink DecisionSeq SATCanvas
abbrev Test := Σ n, Machine n SATMatrixTape.width
def Runs (M : Test) (i : Int) (s : Tape SATMatrixTape.width) (b : Bool) (C : Nat) :=
  ∃ t ≤ C, Call M.2 i s t b i s
def combine (f : Bool → Bool → Bool) (M N : Test) : Test :=
  ⟨_,BooleanLink.machine f M.2 N.2⟩
def invert (M : Test) : Test := ⟨_,PaintLink.choose (fun y => stop SATMatrixTape.width (!y)) M.2⟩
def implies (M N : Test) : Test := invert ⟨_,follow M.2 (invert N).2⟩
variable {M N : Test} {i : Int} {s : Tape SATMatrixTape.width} {b c : Bool} {t u : Nat}

theorem Runs.raise (h : Runs M i s b t) (le : t ≤ u) : Runs M i s b u := by
  obtain ⟨_,ht,p⟩ := h
  exact ⟨_,Nat.le_trans ht le,p⟩

theorem Runs.combine (f : Bool → Bool → Bool) (h : Runs M i s b t) (k : Runs N i s c u) :
    Runs (SATMatrixLogic.combine f M N) i s (f b c) (t+u) := by
  obtain ⟨_,ht,p⟩ := h
  obtain ⟨_,hu,q⟩ := k
  exact ⟨_,Nat.add_le_add ht hu,BooleanLink.call f p q⟩

theorem Runs.invert (h : Runs M i s b t) : Runs (SATMatrixLogic.invert M) i s (!b) t := by
  obtain ⟨k,le,p⟩ := h
  exact ⟨k,le,PaintLink.call (fun y => stop SATMatrixTape.width (!y)) p (stopped ..)⟩

theorem guard (h : Runs M i s b t) (k : b = true → Runs N i s c u) :
    Runs (implies M N) i s (!b || c) (t+u) := by
  have a : Runs ⟨_,follow M.2 (invert N).2⟩ i s (b && !c) (t+u) := by
    obtain ⟨_,ht,p⟩ := h
    cases b
    · exact ⟨_,by omega,fail _ p⟩
    · obtain ⟨_,hu,q⟩ := (k rfl).invert
      exact ⟨_,Nat.add_le_add ht hu,pass p q⟩
  simpa [implies] using a.invert

def onRows (M : SATSlotLogic.Test) : Test := ⟨_,work M.2⟩

theorem rows (r : Saved) {A : SATSlotLogic.Test} {v : SATMatrixTape.Row}
    (h : SATSlotLogic.Runs A i v b t) : Runs (onRows A) i (SATMatrixTape.board r v) b t := by
  obtain ⟨_,le,p⟩ := h
  exact ⟨_,le,working r p⟩

def compareAt (sign : Bool) : Test := ⟨_,index sign SATRegisterEqual.machine.2⟩

theorem onIndex (sign : Bool) (other v active : SATMatrixTape.Row)
    (h : SATSlotLogic.Runs SATRegisterEqual.machine i active b t) :
    Runs (compareAt sign) i (SATMatrixTape.board (pair sign other active) v) b t := by
  obtain ⟨_,le,p⟩ := h
  exact ⟨_,le,saved sign other v p⟩

theorem orient (sign : Bool) (T : Nat → SATMatrixTape.Row) (j k : Nat) :
    save (T j) (T k) = pair sign (T (if sign then k else j)) (T (if sign then j else k)) := by
  cases sign <;> funext z <;> simp only [save,pair,port,TrackProduct.joinTape,SATMatrixTape.flip,
    Bool.false_eq_true,if_false,if_true]

theorem compare_call (sign : Bool) (x : Encoding.FormulaInput) (a d : Ink)
    (j k l : Nat) (lt : l < (Encoding.encodeFormula x).length) (v : SATMatrixTape.Row) :
    Runs (compareAt sign) l (SATMatrixTape.board (save (SATRegisterEqual.input x a d j)
      (SATRegisterEqual.input x a d k)) v)
      (decide ((if sign then j else k) = SATRankOrder.rank x l))
      (SATRegisterEqual.budget (Encoding.encodeFormula x).length) := by

  rw [orient sign]
  exact onIndex sign _ _ _ (SATRegisterEqual.call x a d l (if sign then j else k) lt)

end ATL.Complexity.SATMatrixLogic
