import ATL.Complexity.ATSCellShared

/-! Each actual formula occurrence obtains the same region as the
indexed evaluator. No equations for unused addresses are needed. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed
variable {s : Source} {h : Word} {ask : ATSOracle.Ask s} {ok : s.Valid}

theorem Within.cons {b : Bool} {v : Word} (a : Within s (b::v)) : Within s v :=
  Within.drop (u:=[b]) a

theorem Within.right {v : Word} {f : ATSOracle.Tree s} (a : Within s (putTree f v)) :
    Within s v := by
  have t := putTree_append f [] v
  rw [List.nil_append] at t
  rw [t] at a
  exact a.drop

theorem computed (a : Stable (wire s) h) (e : ATSOracle.Exact s ok ask)
    (f : ATSOracle.Tree s) (r : Word) (d : Within s (putTree f r)) :
    Stored s h (putTree f r) (width s) (ATSOracle.evaluate s ask f).out := by
  induction f generalizing r with
  | atom x =>
    exact standard.label a ok x (fun _ _ _ _ => Iff.rfl) d
  | neg f ih =>
    exact standard.complement a ok (fun _ _ _ _ => Iff.rfl) d (ih _ d.cons.cons.cons)
  | disj f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := d.cons.cons.cons
    exact standard.union a ok (fun _ _ _ _ => Iff.rfl) d (ih _ u) (jh _ u.right)
  | next c f ih =>
    exact standard.step a e (fun _ _ _ _ => Iff.rfl) d (ih r (Within.drop (u:=c.toList) d.cons.cons.cons))
  | always c f ih =>
    exact alwaysLayers a e d (ih _ (Within.drop (u:=c.toList) d.cons.cons.cons)) _ (Nat.le_refl _)
  | «until» c f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := Within.drop (u:=c.toList) d.cons.cons.cons
    exact untilLayers a e d (ih _ u) (jh _ u.right) _ (Nat.le_refl _)

end ATL.Complexity.ATSCell
