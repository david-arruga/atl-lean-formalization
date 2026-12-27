import ATL.Complexity.ImplicitCellEquations

/-! Boolean and next cells hold under any rule agreeing at the current suffix. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable {s : Source} {h r : Word} {R : Rule}
  {c : Mask s} {f g : Tree s} {P T : Fin s.states.val → Prop}

def SameAt (R : Rule) (s : Source) (w : Word) :=
  ∀ u x y i j, R.run s u w x y i j ↔ gateAt s u w x y i j

theorem standard.same (s : Source) (w : Word) : SameAt standard s w :=
  fun _ _ _ _ _ => Iff.rfl

theorem cell {w : Word} (a : R.Stable (wire s) h) (d : Within s w) (g : SameAt R s w)
    {j : Nat} (l : j ≤ width s) (i : Fin s.states.val) :
    ∃ (u : Word) (n : Nat), rad s ≤ n ∧ Before s h u w j i ∧
      (bit h (addr s w j i) = true ↔ Both n (fun x y => gateAt s u w x y i j)) := by
  obtain ⟨u,n,h,b,e⟩ := Rule.atCell a d l i
  exact ⟨u,n,h,b,e.trans (congrBoth (fun x y => g u x y i j))⟩

variable (a : R.Stable (wire s) h)
include a

theorem label (x : Fin s.atoms.val) (d : Within s (putTree (.atom x : Tree s) r))
    (g : SameAt R s (putTree (.atom x : Tree s) r)) :
    Stored s h (putTree (.atom x : Tree s) r) (width s) (fun i => (s.rows i).labels[x.val] = true) := by
  intro i
  obtain ⟨u,n,_,_,e⟩ := cell a d g (Nat.le_refl _) i
  simp only [e,atom,fixed]

theorem complement (d : Within s (putTree (.neg f) r)) (g : SameAt R s (putTree (.neg f) r))
    (x : Stored s h (putTree f r) (width s) P) :
    Stored s h (putTree (.neg f) r) (width s) (fun i => ¬ P i) := by
  have l : (putTree f r).length < (putTree (.neg f) r).length := by simp [putTree]; omega
  intro i
  obtain ⟨u,n,_,b,e⟩ := cell a d g (Nat.le_refl _) i
  simp only [e,neg,b.read l x,fixed]

theorem union (d : Within s (putTree (.disj f g) r)) (same : SameAt R s (putTree (.disj f g) r))
    (x : Stored s h (putTree f (putTree g r)) (width s) P)
    (y : Stored s h (putTree g r) (width s) T) :
    Stored s h (putTree (.disj f g) r) (width s) (fun i => P i ∨ T i) := by
  have l : (putTree f (putTree g r)).length < (putTree (.disj f g) r).length := by simp [putTree]; omega
  have m : (putTree g r).length < (putTree (.disj f g) r).length := by
    rw [putTree_length f] at l; omega
  intro i
  obtain ⟨u,n,_,b,e⟩ := cell a d same (Nat.le_refl _) i
  simp only [e,disj,b.read l x,b.read m y,fixed]

theorem step (d : Within s (putTree (.next c f) r)) (g : SameAt R s (putTree (.next c f) r))
    (x : Stored s h (putTree f r) (width s) P) :
    Stored s h (putTree (.next c f) r) (width s) (s.model.cpre (InputFormula.members c) P) := by
  have l : (putTree f r).length < (putTree (.next c f) r).length := by simp [putTree]; omega
  intro i
  obtain ⟨u,n,t,b,e⟩ := cell a d g (Nat.le_refl _) i
  simp only [e,next]
  exact strategic (w:=putTree f r) (j:=width s) c _ t (b.read l x)

end ATL.Complexity.Implicit.Cells
