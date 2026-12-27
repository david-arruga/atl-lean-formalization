import ATL.Complexity.ATSWideGate

/-! The descending sequence starts at the right operand. The
previous window is a complete target for the coalition test. -/
namespace ATL.Complexity.ATSWide
open Encoding Listed ATSPromise ATSCell
variable {s : Source} {h : Word} {ask : ATSOracle.Ask s} {ok : s.Valid}
  {c : ATSOracle.Team s} {f g : ATSOracle.Tree s} {r : Word}
  {p q : ATSOracle.Region s}

theorem releaseGate
    (m : marked f = true) (u z : Word) (i : Fin s.states.val) (j : Nat) :
    rule.run s u (putTree (.until c f g) r) z i j ↔
    child s u (putTree g r) i ∧ (j = 0 ∨ child s u (putTree f (putTree g r)) i ∨
      query s u (c.toList ++ putTree f (putTree g r)) z i
        (putTree (.until c f g) r).length (j-1)) := by
  simp only [rule,gate,trigger_iff,m,not_true_eq_false,false_and,false_or,true_and]
  simp [putTree,Syntax.sibling_eq]

theorem releaseLayers (a : rule.Stable (wire s) h) (e : ATSOracle.Exact s ok ask)
    (m : marked f = true) (d : Within s (putTree (.until c f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) p)
    (y : Stored s h (putTree g r) (width s) q) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.until c f g) r) j
      (ATSOracle.rounds s ask c (.release p q) q j).out := by
  have t : (putTree f (putTree g r)).length < (putTree (.until c f g) r).length := by
    simp [putTree]; omega
  have n : (putTree g r).length < (putTree (.until c f g) r).length := by
    rw [putTree_length f] at t; omega
  induction j with
  | zero =>
    intro i
    obtain ⟨u,b,v⟩ := rule.atCell a ok d l i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [releaseGate m,true_or,and_true,b.read n y,ATSOracle.rounds]
    exact fixed s _
  | succ j ih =>
    intro i
    obtain ⟨u,b,v⟩ := rule.atCell a ok d l i
    have z := answer e c (putTree f (putTree g r)) i (h:=u) (w:=putTree (.until c f g) r) (j:=j)
      (t:=(ATSOracle.rounds s ask c (.release p q) q j).out) (b.previous (ih (by omega)))
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [releaseGate m,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,
      b.read t x,b.read n y,ATSOracle.rounds,ATSOracle.combine,ATSOracle.batch,ATSOracle.copy_eq,
      Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,Bool.or_eq_true]
    exact (keep s _ _).trans (and_congr_right (fun _ =>
      (exitOr s _ _).trans (or_congr_right z)))

end ATL.Complexity.ATSWide
