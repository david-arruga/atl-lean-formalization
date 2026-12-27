import ATL.Complexity.FlatCoherence

/-! Uniform physical tests for the fragment and every support bit. -/
namespace ATL.Complexity.FlatSAT
open Encoding ATSClauses

open ATSPromise ATSPromise.Syntax ATSRetained.Family
variable {X : Type} {C : Context X} {d q b : X → Nat} {w u x y z : X → Word}

theorem tailRead (g : Emit C w) : Emit C (fun a => (w a).drop 3) :=
  suffix (constant _ 3) g (fun _ => false) true

theorem bodyRead (a : Num C d) (g : Emit C w) : Emit C (fun i => body (d i) (w i)) :=
  suffix a (tailRead g) (fun _ => false) true

theorem tagTest (g : Emit C w) (i j l : Bool) : Test C (fun a => tagAt i j l (w a)) :=
  Guess.eqTest g (append (fixed C [i,j,l]) (tailRead g))

theorem boolTest (g : Emit C w) : Test C (fun a => boolTag (w a)) :=
  (tagTest g false false false).either ((tagTest g false false true).either (tagTest g false true false))

theorem plainTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w) :
    Test C (fun i => plain (d i) (q i) (w i)) :=
  everyTest a b hp g (P:=fun _ => boolTag) (boolTest (probes a b hp g))

theorem checkedTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w) :
    Test C (fun i => checked (d i) (q i) (w i)) := by
  unfold checked
  apply everyTest a b hp g
  have t := probes a b hp g
  have c := lift (size g) a
  exact (boolTest t).either ((tagTest t false true true).both
    (plainTest c (lift (size g) b) (fun z => hp z.1) (bodyRead c t)))

theorem namedTest (a : Num C d) (b : Num C q) (hp : ∀ i, 0 < q i) (g : Emit C w)
    {j : (i : X) → Fin (d i)} (c : Num C (fun i => (j i).val)) :
    Test C (fun i => named (d i) (q i) (w i) (j i)) := by
  unfold named
  apply Test.neg
  apply everyTest a b hp g
  have t := probes a b hp g
  exact ((tagTest t false true true).either
    ((tagTest t true false false).either (tagTest t true false true))).implies
      (Test.bit (ATSCell.bitRead (tailRead t) (lift (size g) c))).neg

end ATL.Complexity.FlatSAT
