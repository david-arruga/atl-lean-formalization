import ATL.Complexity.ATSCellQuery

/-! Exact correspondence at every iteration of the two temporal
operators. The greatest iteration starts at top. Strong until
starts at its right operand, including at the zero layer. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed
variable {s : Source} {h : Word} {ask : ATSOracle.Ask s} {ok : s.Valid}
  {c : ATSOracle.Team s} {f g : ATSOracle.Tree s} {r : Word}
  {p q : ATSOracle.Region s}

def SameAt (R : Rule) (s : Source) (w : Word) :=
  ∀ u z i j, R.run s u w z i j ↔ gateAt s u w z i j

namespace Rule
variable (R : Rule) (a : R.Stable (wire s) h) (e : ATSOracle.Exact s ok ask)
include a e

theorem alwaysLayers (same : SameAt R s (putTree (.always c f) r))
    (d : Within s (putTree (.always c f) r))
    (x : Stored s h (putTree f r) (width s) p) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.always c f) r) j
      (ATSOracle.rounds s ask c (.keep p) (ATSOracle.top s) j).out := by
  have t : (putTree f r).length < (putTree (.always c f) r).length := by simp [putTree]; omega
  unfold SameAt at same
  induction j with
  | zero =>
    intro i
    obtain ⟨u,b,v⟩ := R.atCell a ok d l i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [same,always,true_or,ATSOracle.rounds,ATSOracle.top,Vector.getElem_ofFn]
    exact fixed s True
  | succ j ih =>
    intro i
    obtain ⟨u,b,v⟩ := R.atCell a ok d l i
    have y := ih (by omega)
    have z := answer e c (putTree f r) i (h:=u) (w:=putTree (.always c f) r) (j:=j)
      (t:=(ATSOracle.rounds s ask c (.keep p) (ATSOracle.top s) j).out) (b.previous y)
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [same,always,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel,b.read t x,
      ATSOracle.rounds,ATSOracle.combine,ATSOracle.batch,ATSOracle.copy_eq,
      Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true]
    exact (keep s _ _).trans (and_congr_right (fun _ => z))

theorem untilLayers (same : SameAt R s (putTree (.until c f g) r))
    (d : Within s (putTree (.until c f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) p)
    (y : Stored s h (putTree g r) (width s) q) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.until c f g) r) j
      (ATSOracle.rounds s ask c (.reach p q) q j).out := by
  have t : (putTree f (putTree g r)).length < (putTree (.until c f g) r).length := by
    simp [putTree]; omega
  have m : (putTree g r).length < (putTree (.until c f g) r).length := by
    rw [putTree_length f] at t; omega
  unfold SameAt at same
  induction j with
  | zero =>
    intro i
    obtain ⟨u,b,v⟩ := R.atCell a ok d l i
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [same,untilEq,not_true_eq_false,false_and,or_false,b.read m y,ATSOracle.rounds]
    exact fixed s _
  | succ j ih =>
    intro i
    obtain ⟨u,b,v⟩ := R.atCell a ok d l i
    have z := answer e c (putTree f (putTree g r)) i (h:=u) (w:=putTree (.until c f g) r) (j:=j)
      (t:=(ATSOracle.rounds s ask c (.reach p q) q j).out) (b.previous (ih (by omega)))
    apply Bool.eq_iff_iff.mpr
    rw [v]
    simp only [same,untilEq,Nat.succ_ne_zero,not_false_eq_true,true_and,Nat.add_sub_cancel,
      b.read t x,b.read m y,ATSOracle.rounds,ATSOracle.combine,ATSOracle.batch,ATSOracle.copy_eq,
      Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,Bool.or_eq_true]
    exact (exitOr s _ _).trans (or_congr_right (
      (keep s _ _).trans (and_congr_right (fun _ => z))))

end Rule

variable (a : Stable (wire s) h) (e : ATSOracle.Exact s ok ask)
include a e

theorem alwaysLayers (d : Within s (putTree (.always c f) r))
    (x : Stored s h (putTree f r) (width s) p) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.always c f) r) j
      (ATSOracle.rounds s ask c (.keep p) (ATSOracle.top s) j).out :=
  standard.alwaysLayers a e (fun _ _ _ _ => Iff.rfl) d x j l

theorem untilLayers (d : Within s (putTree (.until c f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) p)
    (y : Stored s h (putTree g r) (width s) q) (j : Nat) (l : j ≤ width s) :
    Stored s h (putTree (.until c f g) r) j
      (ATSOracle.rounds s ask c (.reach p q) q j).out :=
  standard.untilLayers a e (fun _ _ _ _ => Iff.rfl) d x y j l

end ATL.Complexity.ATSCell
