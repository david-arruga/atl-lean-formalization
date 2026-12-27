import ATL.Complexity.FlatFullCriterion

/-! Physical tests for row lookups, both operand addresses and the non-nesting constraint. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable (R : Bool) {X : Type} {C : Context X} {d q b i : X → Nat} {w u x y z : X → Word}

theorem maskTest (t : Emit C u) : Test C (fun a => maskTag (u a)) :=
  (tagTest t false true true).either ((tagTest t true false false).either (tagTest t true false true))

theorem rhsRead (a : Num C d) (p : Num C q) (h : ∀ l, 0 < q l) (t : Emit C u) :
    Emit C (fun l => rhs (d l) (q l) (u l)) :=
  siblingEmit a p h (bodyRead a t)

theorem syntaxTest (a : Num C d) (p : Num C q) (h : ∀ l, 0 < q l) (t : Emit C u) :
    Test C (fun l => syntaxOK R (d l) (q l) (u l)) := by
  have g : Test C (fun _ => R = false) :=
    (Test.bit (letter C R)).neg.iff (by intro; simp)
  exact (maskTest t).implies ((plainTest a p h (bodyRead a t)).both
    (((tagTest t true false false).implies g).both
      ((tagTest t true false true).implies (plainTest a p h (rhsRead a p h t)))))

theorem rows (n : Num C b) (e : Emit C z) (j : Num C i) :
    Emit C (fun l => row (b l) (z l) (i l)) :=
  ATSCell.take n (ATSCell.cut (product j n) e)

theorem atTest (p : Num C q) (n : Num C b) (e : Emit C z) (t : Emit C u) (j : Num C i) :
    Test C (fun l => readAt (q l) (b l) (z l) (u l) (i l)) :=
  valueTest p (rows n e j) t

theorem selectTest {P Q W : X → Prop} [DecidablePred P]
    (a : Test C P) (b : Test C Q) (c : Test C W) :
    Test C (fun l => if P l then Q l else W l) :=
  ((a.both b).either (a.neg.both c)).iff (by intro l; by_cases h : P l <;> simp [h])

end ATL.Complexity.FlatSAT.Temporal
