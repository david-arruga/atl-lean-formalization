import ATL.Complexity.ATSWideRelease

/-! Every structural occurrence has the meaning selected by the
extended decoder. A binary node can contain either kind of
temporal operator at arbitrary depth below it. -/
namespace ATL.Complexity.ATSWide
open Encoding Listed ATSPromise ATSCell
variable {s : Source} {h : Word} {ask : ATSOracle.Ask s} {ok : s.Valid}

theorem unchanged {w : Word} (a : ¬trigger s w) : SameAt rule s w :=
  standardGate a

theorem computed (a : rule.Stable (wire s) h) (e : ATSOracle.Exact s ok ask)
    (f : ATSOracle.Tree s) (r : Word) (d : Within s (putTree f r)) :
    Stored s h (putTree f r) (width s) (value s ask (read f)) := by
  induction f generalizing r with
  | atom x =>
    simp only [read,value]
    exact rule.label a ok x (unchanged (by simp [trigger,Syntax.tagAt,putTree])) d
  | neg f ih =>
    simp only [read,value]
    exact rule.complement a ok (unchanged (by simp [trigger,Syntax.tagAt,putTree])) d (ih _ d.cons.cons.cons)
  | disj f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := d.cons.cons.cons
    simp only [read,value]
    exact rule.union a ok (unchanged (by simp [trigger,Syntax.tagAt,putTree])) d (ih _ u) (jh _ u.right)
  | next c f ih =>
    simp only [read,value]
    exact rule.step a e (unchanged (by simp [trigger,Syntax.tagAt,putTree])) d (ih r (Within.drop (u:=c.toList) d.cons.cons.cons))
  | always c f ih =>
    simp only [read,value]
    exact rule.alwaysLayers a e (unchanged (by simp [trigger,Syntax.tagAt,putTree])) d
      (ih _ (Within.drop (u:=c.toList) d.cons.cons.cons)) _ (Nat.le_refl _)
  | «until» c f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := Within.drop (u:=c.toList) d.cons.cons.cons
    by_cases m : marked f = true
    · simp only [read,m,if_true,value,ATSOracle.release]
      exact releaseLayers a e m d (ih _ u) (jh _ u.right) _ (Nat.le_refl _)
    · simp only [read,m]
      exact rule.untilLayers a e (unchanged (mt (trigger_iff ..).mp m)) d
        (ih _ u) (jh _ u.right) _ (Nat.le_refl _)

end ATL.Complexity.ATSWide
