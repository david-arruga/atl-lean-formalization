import ATL.Complexity.ATSDecisionResult

/-! MC-011. Every submitted SAT word comes from a nonempty,
numbered three-literal instance, even on invalid ATS input.
Accuracy on that domain alone suffices. In particular there is
no convention about oracle answers on malformed bit strings. -/
namespace ATL.Complexity.ATSDecision
open Encoding ATSClauses ATSService
variable (a : Oracle)

def OnInstances := ∀ {m n : Nat} (x : Instance m n),
    a (Binary.write x).out = true ↔ Satisfiable x

theorem on_instances (h : Exact a) : OnInstances a :=
  fun x => (h _).trans (Binary.write_correct x)

theorem submitted (w u : Word) (e : u ∈ queries a w) :
    ∃ (m n : Nat) (x : Instance m n), u = (Binary.write x).out ∧
      m ≤ 2*w.length+1 ∧ n ≤ 2*w.length+1 := by
  unfold queries at e
  split at e
  · contradiction
  · rename_i s h
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp e
    have l := ATSQuery.dimensions s r.state (fun i => r.coalition[i.val])
      (fun i => r.target[i.val])
    rw [(ATSDecode.parse_iff ..).mp h]
    refine ⟨_,_,CNF.translate (form s r.coalition r.target r.state),?_,
      l.2.2.2.1,l.2.2.2.2⟩
    rw [image,request_word,Binary.write_eq]

theorem accurate (h : OnInstances a) (w : Word) : Accurate a w := by
  intro u e
  obtain ⟨_,_,x,rfl,_⟩ := submitted a w u e
  exact (h x).trans (Binary.write_correct x).symm

theorem full (h : OnInstances a) (w : Word) :
    result a w = original w ∧
    (accept a w = true ↔ ATSOnWords.Holds w) ∧
    work a w ≤ 768*(w.length+1)^4 ∧
    (queries a w).length ≤ w.length+w.length^3 :=
  ⟨agrees a w (accurate a h w),local_decision a w (accurate a h w)⟩

theorem validation (h : OnInstances a) (x : Listed.Source) :
    ATSCheck.validation a x = ATSCheck.validation ATSSAT.solve x := by
  apply ATSCheck.same_validation
  have t := accurate a h (Listed.Wire.encode x)
  intro u m
  rw [← (success a x).2.1] at m
  exact Bool.eq_iff_iff.mpr ((t u m).trans (ATSSAT.solve_iff u).symm)

theorem count_valid (h : OnInstances a) (x : Listed.Source) (v : x.Valid) :
    (queries a (Listed.Wire.encode x)).length =
      (1+ATSOracle.batches x x.formula)*x.states.val := by
  rw [(success a x).2.1]
  rw [ATSCheck.calls,validation a h x,
    if_pos ((ATSCheck.validation_iff ATSSAT.solve x ATSSAT.solve_iff).mpr v),
    Nat.add_mul,Nat.one_mul]

theorem count_invalid (h : OnInstances a) (x : Listed.Source) (v : ¬ x.Valid) :
    (queries a (Listed.Wire.encode x)).length = x.states.val := by
  rw [(success a x).2.1]
  rw [ATSCheck.calls,validation a h x,
    if_neg (mt (ATSCheck.validation_iff ATSSAT.solve x ATSSAT.solve_iff).mp v),Nat.add_zero]

end ATL.Complexity.ATSDecision
