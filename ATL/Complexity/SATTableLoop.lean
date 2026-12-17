import ATL.Complexity.SATTableCounter

/-! On every visit a consumer returns to the left delimiter and
preserves the current mask. Its extra track may change outside the
table. The budget must cover accepted and rejected candidates alike. -/
namespace ATL.Complexity.SATTableLoop
open Encoding SATCanvas SATMaskTrace SATTableCounter DecisionLink DecisionCycle SATChoices

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

def machine {m : Nat} (M : Machine m space) := loop M SATSparseCarry.machine

variable {m : Nat} (M : Machine m space) (C : Nat) (update : Ink → Word → Ink)

def Visits : Prop := ∀ (a : Ink) (w : Word), w.length = dim x →
  ∃ t ≤ C, Call M (-3) (frame x w a) t true (-3) (frame x w (update a w))

theorem run (visit : Visits x M C update) {w u : Word} {ws : List Word}
    (h : Trace w ws true u) (len : ∀ v ∈ ws, v.length = dim x) (a : Ink) :
    ∃ t, t+1 ≤ ws.length*(C+2*B+9) ∧ Call (machine M) (-3) (frame x w a)
      t true (-3) (frame x u (ws.foldl update a)) := by
  generalize eq : true = c at h
  induction h generalizing a with
  | @last w c u e =>
    obtain ⟨_,le,p⟩ := visit a w (len w (by simp))
    have q := SATTableCounter.call x w (update a w) (len w (by simp))
    rw [e,← eq] at q
    rw [← eq]
    refine ⟨_,?_,done p q⟩
    simp only [List.length_cons,List.length_nil]; omega
  | @more w v ws c u e _ ih =>
    obtain ⟨_,le,p⟩ := visit a w (len w (by simp))
    have q := SATTableCounter.call x w (update a w) (len w (by simp))
    rw [e] at q
    obtain ⟨_,ht,d⟩ := ih (fun z hz => len z (List.mem_cons_of_mem _ hz)) (update a w) eq
    refine ⟨_,?_,again p q d⟩
    rw [List.length_cons,Nat.succ_mul ws.length]; omega

theorem enumerate (visit : Visits x M C update) :
    ∃ t, t+1 ≤ 2^(dim x)*(C+2*B+9) ∧ Call (machine M) (-3) (start x)
      t true (-3) (frame x (zero (dim x)) ((masks (dim x)).foldl update SATLayout.clear)) := by
  have a := run x M C update visit (full (dim x)) (fun _ h => width h) SATLayout.clear
  rw [count,SATTableCounter.initial] at a
  exact a

def empty := machine (DecisionSeq.stop space true)

theorem cycle :
    ∃ t, t+1 ≤ 2^(dim x)*(2*B+9) ∧ Call empty (-3) (start x) t true (-3) (start x) := by
  have a := enumerate x (DecisionSeq.stop space true) 0 (fun y _ => y)
    (fun _ _ _ => ⟨0,Nat.le_refl _,DecisionSeq.stopped _ _ true⟩)
  have same (ws : List Word) : ws.foldl (fun (y : Ink) _ => y) SATLayout.clear =
      SATLayout.clear := by
    induction ws <;> simp_all only [List.foldl_nil,List.foldl_cons]
  rw [same,SATTableCounter.initial,Nat.zero_add] at a
  exact a

end ATL.Complexity.SATTableLoop
