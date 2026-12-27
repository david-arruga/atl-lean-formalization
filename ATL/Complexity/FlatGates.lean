import ATL.Complexity.FlatTests

/-! Certificate gates and full-mask comparisons are polynomial even on arbitrary words. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat} {w u x y z : X → Word}

theorem equivTest {P R : X → Prop} (a : Test C P) (b : Test C R) : Test C (fun i => P i ↔ R i) :=
  ((a.implies b).both (b.implies a)).iff (fun _ => iff_iff_implies_and_implies.symm)

theorem valueTest (b : Num C q) (c : Emit C x) (t : Emit C u) :
    Test C (fun i => value (q i) (x i) (u i)) :=
  Test.bit (ATSCell.bitRead c (plus b (size t)))

theorem lawTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (c : Emit C x) (t : Emit C u) :
    Test C (fun i => law (d i) (q i) (x i) (u i)) := by
  have v := tailRead t
  have h := valueTest b c t
  have l := valueTest b c v
  have r := valueTest b c (siblingEmit a b hp v)
  have f := Test.bit (ATSCell.bitRead c (Destination.read b hp v).2.1)
  exact ((tagTest t false false false).implies (equivTest h f)).both
    (((tagTest t false false true).implies (equivTest h l.neg)).both
    ((tagTest t false true false).implies (equivTest h (l.either r))))

theorem coherentTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w) (c : Emit C x) :
    Test C (fun i => coherent (d i) (q i) (w i) (x i)) := by
  unfold coherent
  apply everyTest a b hp g
  exact lawTest (lift (size g) a) (lift (size g) b) (fun z => hp z.1)
    (lift (size g) c) (probes a b hp g)

theorem grandTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w) (t : Emit C u) :
    Test C (fun i => grand (d i) (q i) (w i) (u i)) := by
  unfold grand
  apply Test.all a
  exact (namedTest (lift a a) (lift a b) (fun z => hp z.1) (lift a g) (j:=fun z => z.2)
    (index a)).implies (Test.bit (ATSCell.bitRead (lift a (tailRead t)) (index a)))

end ATL.Complexity.FlatSAT
