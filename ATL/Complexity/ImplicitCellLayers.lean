import ATL.Complexity.ImplicitCellShared

/-! Safety starts at the whole state set. Strong until starts at the right operand. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable {s : Source} {h r : Word} {R : Rule}
  {c : Mask s} {f g : Tree s} {P T : Fin s.states.val → Prop}

variable (a : R.Stable (wire s) h)
include a

theorem alwaysLayers (d : Within s (putTree (.always c f) r))
    (same : SameAt R s (putTree (.always c f) r))
    (x : Stored s h (putTree f r) (width s) P) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.always c f) r) j (s.model.safeLayer (InputFormula.members c) P j) := by
  have t : (putTree f r).length < (putTree (.always c f) r).length := by simp [putTree]; omega
  induction j with
  | zero =>
    intro i
    obtain ⟨u,n,_,_,e⟩ := cell a d same l i
    simp only [e,always,true_or,fixed]
    exact iff_of_true trivial trivial
  | succ j ih =>
    intro i
    obtain ⟨u,n,g,b,e⟩ := cell a d same l i
    simp only [e,always,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,b.read t x,bothAnd]
    apply and_congr_right
    intro _
    exact strategic c _ g (b.previous (ih (by omega)))

theorem untilLayers (d : Within s (putTree (.until c f g) r))
    (same : SameAt R s (putTree (.until c f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) P)
    (y : Stored s h (putTree g r) (width s) T) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.until c f g) r) j (s.model.untilLayer (InputFormula.members c) P T j) := by
  have t : (putTree f (putTree g r)).length < (putTree (.until c f g) r).length := by
    simp [putTree]; omega
  have m : (putTree g r).length < (putTree (.until c f g) r).length := by
    rw [putTree_length f] at t; omega
  induction j with
  | zero =>
    intro i
    obtain ⟨u,n,_,b,e⟩ := cell a d same l i
    simp only [e,untilEq,not_true_eq_false,false_and,or_false,b.read m y,fixed]
    rfl
  | succ j ih =>
    intro i
    obtain ⟨u,n,p,b,e⟩ := cell a d same l i
    simp only [e,untilEq,Nat.succ_ne_zero,not_false_eq_true,true_and,Nat.add_sub_cancel,
      b.read t x,b.read m y,bothOr,bothAnd]
    exact or_congr Iff.rfl (and_congr Iff.rfl (strategic c _ p (b.previous (ih (by omega)))))

end ATL.Complexity.Implicit.Cells
