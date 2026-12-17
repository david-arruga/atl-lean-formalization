import ATL.Complexity.SATMaskTrace

/-! A continuation may update the right segment on every visit.
The counter itself never reads this segment. The step budget includes
the last overflow and both transfers on continuing iterations. -/
namespace ATL.Complexity.SATMaskLoop
open Encoding SATChoices SATMaskCounter SATMaskTrace DecisionLink DecisionCycle

variable {m : Nat} (M : Machine m 0) (l : Strip) (n C : Nat) (update : Strip → Word → Strip)

def Visits : Prop := ∀ (r : Strip) (w : Word), w.length = n →
  ∃ t ≤ C, Call M l.length (frame l r w) t true l.length (frame l (update r w) w)

theorem run (visit : Visits M l n C update) {w u : Word} {ws : List Word}
    (h : Trace w ws true u) (len : ∀ v ∈ ws, v.length = n) (r : Strip) :
    ∃ t, t+1 ≤ ws.length*(C+2*n+5) ∧ Call (loop M machine) l.length (frame l r w)
      t true l.length (frame l (ws.foldl update r) u) := by
  generalize eq : true = c at h
  induction h generalizing r with
  | @last w c u e =>
    obtain ⟨_,le,a⟩ := visit r w (len w (by simp))
    have b := SATMaskCounter.call l (update r w) w
    rw [e,← eq,len w (by simp)] at b
    rw [← eq]
    refine ⟨_,?_,done a b⟩
    simp only [List.length_cons,List.length_nil]; omega
  | @more w v ws c u e _ ih =>
    obtain ⟨_,le,a⟩ := visit r w (len w (by simp))
    have b := SATMaskCounter.call l (update r w) w
    rw [e,len w (by simp)] at b
    obtain ⟨_,ht,d⟩ := ih (fun z hz => len z (List.mem_cons_of_mem _ hz)) (update r w) eq
    refine ⟨_,?_,again a b d⟩
    rw [List.length_cons,Nat.succ_mul ws.length]; omega

theorem enumerate (visit : Visits M l n C update) (r : Strip) :
    ∃ t, t+1 ≤ 2^n*(C+2*n+5) ∧ Call (loop M machine) l.length (frame l r (zero n))
      t true l.length (frame l ((masks n).foldl update r) (zero n)) := by
  rw [← count]
  exact run M l n C update visit (full n) (fun _ h => width h) r

theorem cycle (r : Strip) :
    ∃ t, t+1 ≤ 2^n*(2*n+5) ∧ Call (loop (DecisionSeq.stop 0 true) machine)
      l.length (frame l r (zero n)) t true l.length (frame l r (zero n)) := by
  have a := enumerate (DecisionSeq.stop 0 true) l n 0 (fun y _ => y)
    (fun _ _ _ => ⟨0,Nat.le_refl _,DecisionSeq.stopped _ _ true⟩) r
  have same (ws : List Word) : ws.foldl (fun (y : Strip) _ => y) r = r := by
    induction ws <;> simp_all only [List.foldl_nil,List.foldl_cons]
  simpa only [Nat.zero_add,same] using a

end ATL.Complexity.SATMaskLoop
