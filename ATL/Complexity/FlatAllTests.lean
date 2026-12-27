import ATL.Complexity.FlatInspect

/-! Compose field readers, Boolean gates, ballot and path checks for arbitrary separated inputs. -/
namespace ATL.Complexity.FlatSAT.Temporal
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable (R : Bool) {X : Type} {C : Context X} {d q b i : X → Nat} {w u x y z : X → Word}

theorem acceptTest (a : Num C d) (p : Num C q) (h : ∀ l, 0 < q l) (n : Num C b)
    (g : Emit C w) (c : Emit C x) (v : Emit C y) (e : Emit C z) :
    Test C (fun l => accept R (d l) (q l) (b l) (w l) (x l) (y l) (z l)) := by
  have s : Test C (fun l => ∃ j, named (d l) (q l) (w l) j) := by
    apply Test.someIndex a
    exact namedTest (lift a a) (lift a p) (fun u => h u.1) (lift a g) (j:=fun u => u.2) (index a)
  have l := size g
  have r : Test C (fun i => every (d i) (q i) (w i) (syntaxOK R (d i) (q i))) := by
    apply everyTest a p h g
    exact syntaxTest R (lift l a) (lift l p) (fun u => h u.1) (probes a p h g)
  unfold accept
  apply r.both
  apply s.both
  apply (valueTest p c g).both
  apply (Guess.eqTest (rows n e (constant C 0)) c).both
  apply Test.both
  · apply Test.all n
    exact coherentTest (lift n a) (lift n p) (fun u => h u.1) (lift n g)
      (rows (lift n n) (lift n e) (index n))
  · apply everyTest a p h g
    exact obeyTest R (lift l a) (lift l p) (fun u => h u.1) (lift l n) (lift l g)
      (lift l c) (lift l v) (lift l e) (probes a p h g)

end ATL.Complexity.FlatSAT.Temporal
