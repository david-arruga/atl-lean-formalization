import ATL.Complexity.ATSCellRounds

/-! Local consequences shared by both readings of the binary
syntax. Inside an operand the reading can change recursively. -/
namespace ATL.Complexity.ATSCell
open Encoding Listed
variable {s : Source} {h : Word} {ask : ATSOracle.Ask s} {ok : s.Valid}
  {c : ATSOracle.Team s} {f g : ATSOracle.Tree s} {r : Word}
  {p q : ATSOracle.Region s}

namespace Rule
variable (R : Rule) (a : R.Stable (wire s) h)
include a

theorem label (valid : s.Valid) (x : Fin s.atoms.val)
    (same : SameAt R s (putTree (.atom x : ATSOracle.Tree s) r))
    (d : Within s (putTree (.atom x : ATSOracle.Tree s) r)) :
    Stored s h (putTree (.atom x : ATSOracle.Tree s) r) (width s)
      (Vector.ofFn fun i => (s.rows i).labels[x.val]) := by
  intro i
  obtain ⟨u,_,v⟩ := R.atCell a valid d (Nat.le_refl _) i
  apply Bool.eq_iff_iff.mpr
  rw [v]
  unfold SameAt at same
  simp only [same,atom,Vector.getElem_ofFn,Fin.eta]
  exact fixed s _

theorem complement (valid : s.Valid) (same : SameAt R s (putTree (.neg f) r))
    (d : Within s (putTree (.neg f) r)) (x : Stored s h (putTree f r) (width s) p) :
    Stored s h (putTree (.neg f) r) (width s) (Vector.ofFn fun i => !p[i.val]) := by
  have l : (putTree f r).length < (putTree (.neg f) r).length := by simp [putTree]; omega
  intro i
  obtain ⟨u,b,v⟩ := R.atCell a valid d (Nat.le_refl _) i
  apply Bool.eq_iff_iff.mpr
  rw [v]
  unfold SameAt at same
  simp only [same,neg,b.read l x,Vector.getElem_ofFn]
  exact (fixed s _).trans (by simp)

theorem union (valid : s.Valid) (same : SameAt R s (putTree (.disj f g) r))
    (d : Within s (putTree (.disj f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) p)
    (y : Stored s h (putTree g r) (width s) q) :
    Stored s h (putTree (.disj f g) r) (width s) (Vector.ofFn fun i => p[i.val] || q[i.val]) := by
  have l : (putTree f (putTree g r)).length < (putTree (.disj f g) r).length := by simp [putTree]; omega
  have m : (putTree g r).length < (putTree (.disj f g) r).length := by
    rw [putTree_length f] at l; omega
  intro i
  obtain ⟨t,b,v⟩ := R.atCell a valid d (Nat.le_refl _) i
  apply Bool.eq_iff_iff.mpr
  rw [v]
  unfold SameAt at same
  simp only [same,disj,b.read l x,b.read m y,Vector.getElem_ofFn,Bool.or_eq_true]
  exact fixed s _

theorem step (e : ATSOracle.Exact s ok ask) (same : SameAt R s (putTree (.next c f) r))
    (d : Within s (putTree (.next c f) r)) (x : Stored s h (putTree f r) (width s) p) :
    Stored s h (putTree (.next c f) r) (width s) (ATSOracle.rounds s ask c .step p 1).out := by
  have l : (putTree f r).length < (putTree (.next c f) r).length := by simp [putTree]; omega
  intro i
  obtain ⟨u,b,v⟩ := R.atCell a ok d (Nat.le_refl _) i
  apply Bool.eq_iff_iff.mpr
  rw [v]
  unfold SameAt at same
  simp only [same,next,ATSOracle.rounds,ATSOracle.combine,ATSOracle.batch,
    ATSOracle.copy_eq,Vector.getElem_ofFn,Fin.eta]
  exact answer e c (putTree f r) i (before b l x)

end Rule
end ATL.Complexity.ATSCell
