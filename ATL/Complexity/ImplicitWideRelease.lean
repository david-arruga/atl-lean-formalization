import ATL.Complexity.ImplicitWideGate

/-! Release requires its right operand immediately and on every continuing round. -/
namespace ATL.Complexity.Implicit.Cells.Wide
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
open ATSWide (marked)
variable {s : Source} {h : Word} {c : Mask s} {f g : Tree s} {r : Word}
  {P T : Fin s.states.val → Prop}

theorem releaseGate
    (m : marked f = true) (u z y : Word) (i : Fin s.states.val) (j : Nat) :
    rule.run s u (putTree (.until c f g) r) z y i j ↔
    child s u (putTree g r) i ∧ (j = 0 ∨ child s u (putTree f (putTree g r)) i ∨
      query s u (c.toList ++ putTree f (putTree g r)) z y i
        (putTree (.until c f g) r).length (j-1)) := by
  simp only [rule,gate,trigger_iff,m,not_true_eq_false,false_and,false_or,true_and]
  simp [putTree,Syntax.sibling_eq]


theorem releaseLayers (a : rule.Stable (wire s) h)
    (m : marked f = true) (d : Within s (putTree (.until c f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) P)
    (y : Stored s h (putTree g r) (width s) T) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.until c f g) r) j
      (FiniteClock.releaseLayer s.model.toGame (InputFormula.members c) P T j) := by
  have t : (putTree f (putTree g r)).length < (putTree (.until c f g) r).length := by
    simp [putTree]; omega
  have e : (putTree g r).length < (putTree (.until c f g) r).length := by
    rw [putTree_length f] at t; omega
  induction j with
  | zero =>
    intro i
    obtain ⟨u,n,_,b,z⟩ := Rule.atCell a d l i
    simp only [z,releaseGate m,true_or,and_true,b.read e y,fixed]
    rfl
  | succ j ih =>
    intro i
    obtain ⟨u,n,p,b,z⟩ := Rule.atCell a d l i
    simp only [z,releaseGate m,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,
      b.read t x,b.read e y,bothAnd,bothOr]
    exact and_congr Iff.rfl (or_congr Iff.rfl (strategic c _ p (b.previous (ih (by omega)))))

end ATL.Complexity.Implicit.Cells.Wide
