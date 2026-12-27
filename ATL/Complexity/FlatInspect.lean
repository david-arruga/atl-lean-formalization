import ATL.Complexity.FlatBoundTests

/-! All four tests use computed addresses and time bounds. The choice of the binary interpretation is made on the physical marker. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable (R : Bool) {X : Type} {C : Context X} {d q b i : X → Nat} {w u x y z : X → Word}

theorem inspectTest (a : Num C d) (p : Num C q) (h : ∀ l, 0 < q l)
    (n : Num C b) (e : Emit C z) (t : Emit C u) :
    Test C (fun l => inspect R (d l) (q l) (b l) (z l) (u l)) := by
  classical
  have g := bodyRead a t
  have v := rhsRead a p h t
  have s := atTest p n e g (constant C 1)
  have f := globalTest p n e g
  have r := (timeTest true p n e g v).neg
  have wait := timeTest false p n e g v
  have m := (Test.bit (letter C R)).both (tagTest g false true false)
  apply (selectTest (tagTest t false true true) s
    (selectTest (tagTest t true false false) f (selectTest m r wait))).iff
  intro l
  simp only [inspect,kind,modal,unaryG]
  by_cases a : tagAt false true true (u l) <;> by_cases b : tagAt true false false (u l) <;>
    by_cases c : R = true ∧ tagAt false true false (body (d l) (u l)) <;> simp [a,b,c,short,polar] <;> grind

theorem obeyTest (a : Num C d) (p : Num C q) (h : ∀ l, 0 < q l) (n : Num C b)
    (g : Emit C w) (c : Emit C x) (v : Emit C y) (e : Emit C z) (t : Emit C u) :
    Test C (fun l => obey R (d l) (q l) (b l) (w l) (x l) (y l) (z l) (u l)) := by
  have r := valueTest p c t
  have s := inspectTest R a p h n e t
  exact (maskTest t).implies
    ((r.implies ((electTest a v t).implies s)).both
    (r.neg.implies (((grandTest a p h g t).either (challengeTest a g v t)).implies s.neg)))

end ATL.Complexity.FlatSAT.Temporal
