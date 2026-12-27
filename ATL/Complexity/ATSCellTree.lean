import ATL.Complexity.ATSCellRounds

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
    intro i
    obtain ⟨u,_,v⟩ := atCell a ok d (Nat.le_refl _) i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [atom,ATSOracle.evaluate,ATSOracle.node,ATSOracle.plain,Vector.getElem_ofFn,Fin.eta]
    exact fixed s _
  | neg f ih =>
    have l : (putTree f r).length < (putTree (.neg f) r).length := by simp [putTree]; omega
    have x := ih r d.cons.cons.cons
    intro i
    obtain ⟨u,b,v⟩ := atCell a ok d (Nat.le_refl _) i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [neg,b.read l x,ATSOracle.evaluate,ATSOracle.node,ATSOracle.plain,
      ATSOracle.sequence,Vector.getElem_ofFn]
    exact (fixed s _).trans (by simp)
  | disj f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := d.cons.cons.cons
    have x := ih _ u
    have y := jh _ u.right
    have l : (putTree f (putTree g r)).length < (putTree (.disj f g) r).length := by simp [putTree]; omega
    have m : (putTree g r).length < (putTree (.disj f g) r).length := by
      rw [putTree_length f] at l; omega
    intro i
    obtain ⟨t,b,v⟩ := atCell a ok d (Nat.le_refl _) i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [disj,b.read l x,b.read m y,ATSOracle.evaluate,ATSOracle.node,ATSOracle.plain,
      ATSOracle.sequence,Vector.getElem_ofFn,Bool.or_eq_true]
    exact fixed s _
  | next c f ih =>
    have l : (putTree f r).length < (putTree (.next c f) r).length := by simp [putTree]; omega
    have x := ih r (Within.drop (u:=c.toList) d.cons.cons.cons)
    intro i
    obtain ⟨u,b,v⟩ := atCell a ok d (Nat.le_refl _) i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [next,ATSOracle.evaluate,ATSOracle.node,ATSOracle.sequence,ATSOracle.rounds,
      ATSOracle.combine,ATSOracle.batch,ATSOracle.copy_eq,Vector.getElem_ofFn,Fin.eta]
    exact answer e c (putTree f r) i (before b l x)
  | always c f ih =>
    exact alwaysLayers a e d (ih _ (Within.drop (u:=c.toList) d.cons.cons.cons)) _ (Nat.le_refl _)
  | «until» c f g ih jh =>
    have u : Within s (putTree f (putTree g r)) := Within.drop (u:=c.toList) d.cons.cons.cons
    exact untilLayers a e d (ih _ u) (jh _ u.right) _ (Nat.le_refl _)

end ATL.Complexity.ATSCell
