import ATL.Complexity.ATSSNSATPolicy

/-! Every compatible outcome from a true root reaches the target
after at most r+1 transitions. This explicit deadline works with
the same policy independently of formula depth. -/
namespace ATL.Complexity.ATSSNSAT
variable {m n p : Nat} (x : Instance m n p) (r : Fin p)

/-- The policy witnesses the outer until in the formula of depth k+1. -/
def Witness (k : Nat) :=
  ∀ path, (system x).toModel.Outcome coalition (.root r) (fun _ => policy x) path →
    ∃ i ≤ r.val+1, Done x k (path i) ∧ ∀ j < i, label x (path j) 0 ≠ true

theorem bounded_witness (k : Nat) (lt : r.val ≤ k) (yes : answer x r = true) :
    Witness x r k := by
  have claim (d : Nat) : ∀ u : Fin p, u.val < d → u.val ≤ k → answer x u = true →
      Witness x u k := by
    induction d with
    | zero => intro u h; omega
    | succ d ih =>
      intro u hu le on path h
      have start : label x (path 0) 0 ≠ true := by rw [h.1]; exact Bool.false_ne_true
      have first := (system x).toModel.outcome_first h
      rcases descent x u k le on (path 1) first with hit | ⟨v,hv,ok,e⟩
      · exact ⟨1,by omega,hit,fun j hj => by rw [show j = 0 by omega]; exact start⟩
      · let tail := fun i => path (i+1)
        have rest : (system x).toModel.Outcome coalition (.root v) (fun _ => policy x) tail :=
          ⟨e,fun i => h.2 (i+1)⟩
        obtain ⟨i,hi,last,before⟩ := ih v (by omega) (by omega) ok tail rest
        refine ⟨i+1,by omega,last,?_⟩
        intro j hj
        cases j with
        | zero => exact start
        | succ j => exact before j (by omega)
  exact claim p r r.isLt lt yes

theorem witness_sound (k : Nat) (h : Witness x r k) :
    (system x).toModel.Satisfies (psi m p (k+1)) (.root r) := by
  refine ⟨fun _ => policy x,?_⟩
  intro path ok
  obtain ⟨i,_,hit,before⟩ := h path ok
  exact ⟨i,hit,before⟩

theorem three_way (k : Nat) (le : r.val ≤ k) :
    ((system x).toModel.Satisfies (psi m p (k+1)) (.root r) ↔ Witness x r k) ∧
    (Witness x r k ↔ answer x r = true) := by
  have truth := correct x r (k+1) (by omega)
  have e := bounded_witness x r k le
  have w := witness_sound x r k
  exact ⟨⟨fun h => e (truth.mp h),w⟩,⟨fun h => truth.mp (w h),e⟩⟩

end ATL.Complexity.ATSSNSAT
