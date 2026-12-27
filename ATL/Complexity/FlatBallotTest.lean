import ATL.Complexity.FlatBallot

/-! The three-block verifier on separated fields. The challenge index and all ballots are total positional reads. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat} {w u x y z : X → Word}

theorem numEq {j : X → Nat} (a : Num C d) (b : Num C j) :
    Test C (fun i => d i = j i) :=
  (Test.bit (equal a b)).iff (fun _ => beq_iff_eq)

theorem electTest (a : Num C d) (v : Emit C y) (t : Emit C u) :
    Test C (fun i => elect (d i) (y i) (u i)) := by
  unfold elect
  apply Test.all a
  exact (Test.bit (ATSCell.bitRead (lift a (tailRead t)) (index a))).implies
    (numEq (Guess.read (lift a v) (plus (index a) (constant _ 1))) (lift a (size t)))

theorem challengeTest (a : Num C d) (g : Emit C w) (v : Emit C y) (t : Emit C u) :
    Test C (fun i => challenge (d i) (w i) (y i) (u i)) := by
  unfold challenge
  apply (numEq (Guess.read v (constant _ 0)) (size t)).both
  apply Test.all a
  have j := Guess.read (lift a v) (plus (index a) (constant _ 1))
  have b := lift a (plus (size g) (constant _ 1))
  have h := (Test.bit (lt j b)).iff (q:=fun i => ballot (y i.1) i.2 < base (w i.1))
    (by intro i; simp [ballot,base])
  exact h.implies (Test.bit (ATSCell.bitRead (lift a (tailRead t)) (index a)))

theorem obeyTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w)
    (c : Emit C x) (v : Emit C y) (e : Emit C z) (t : Emit C u) :
    Test C (fun i => obey (d i) (q i) (w i) (x i) (y i) (z i) (u i)) := by
  have r := valueTest b c t
  have s := valueTest b e (bodyRead a t)
  exact (tagTest t false true true).implies
    ((r.implies ((electTest a v t).implies s)).both
    (r.neg.implies (((grandTest a b hp g t).either (challengeTest a g v t)).implies s.neg)))

theorem acceptTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w)
    (c : Emit C x) (v : Emit C y) (e : Emit C z) :
    Test C (fun i => accept (d i) (q i) (w i) (x i) (y i) (z i)) := by
  have s : Test C (fun i => ∃ j, named (d i) (q i) (w i) j) := by
    apply Test.someIndex a
    exact namedTest (lift a a) (lift a b) (fun u => hp u.1) (lift a g) (j:=fun u => u.2) (index a)
  unfold accept
  apply (checkedTest a b hp g).both
  apply s.both
  apply (valueTest b c g).both
  apply (coherentTest a b hp g c).both
  apply (coherentTest a b hp g e).both
  apply everyTest a b hp g
  let l := size g
  exact obeyTest (lift l a) (lift l b) (fun u => hp u.1) (lift l g) (lift l c)
    (lift l v) (lift l e) (probes a b hp g)

end ATL.Complexity.FlatSAT
