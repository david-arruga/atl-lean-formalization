import ATL.Satisfiability.TreeWeightedRow

open ATL ATL.TreeAutomaton ATL.TreeAutomaton.Eval
open ATL.TreeAutomaton.Eval.Profile
#guard (Profile.test (k := 2) (by decide) #v[] 0 0).out
#guard (Profile.test (k := 2) (by decide) #v[] 0 0).probes == 1
#guard (Profile.test (k := 1) (by decide) #v[true,false,true] 0 0).out
#guard (Profile.test (k := 2) (by decide) #v[false,false] 0 3).out
#guard !(Profile.test (k := 2) (by decide) #v[true,false] 0 1).out
#guard (Profile.test (k := 2) (by decide) #v[false,true] 0 1).out
#guard !(Profile.test (k := 2) (by decide) #v[false,true] 0 2).out
#guard (Profile.test (k := 2) (by decide) #v[true,false] 0 2).out
#guard (Profile.test (k := 2) (by decide) #v[true,true] 0 2).probes == 29
#guard (Profile.test (k := 2) (by decide) #v[true,true] 0 3).probes == 29
#guard (Profile.test (k := 3) (by decide) #v[false,true,false] 10 2).out
#guard !(Profile.test (k := 3) (by decide) #v[false,true,true] 10 2).out
def allDigits (n k : Nat) (hk : 0 < k) : Bool :=
  (bits n).all fun mask =>
    (List.finRange (k^n)).all fun i =>
      (List.finRange (k^n)).all fun j =>
        let a := Vector.ofFn mask
        let r := Profile.test hk a i j
        let s := agree a (MoveTable.profileOfIndex hk i) (MoveTable.profileOfIndex hk j)
        r.out == s && r.probes == 14*n + 1
#guard (List.range 5).all fun n => (List.range 3).all fun k => allDigits n (k+1) (by omega)

namespace ATL.TreeAutomaton.Eval.Weighted.Tests
open AlternatingTree


def checkMatrix (n k : Nat) (hk : 0 < k) : Bool :=
  let ids := List.finRange (k^n)
  (bits n).all fun mask =>
    (bits (k^n)).all fun reply =>
      [false,true].all fun b =>
        let t := Weighted.matrix hk ids (Vector.ofFn mask) b (fun j => ⟨reply j,11⟩)
        t.out == modalB hk (Vector.ofFn mask) b reply &&
        t.probes == Weighted.matrixCost n (k^n) 11
#guard checkMatrix 0 1 (by decide)
#guard checkMatrix 1 1 (by decide)
#guard checkMatrix 1 2 (by decide)
#guard checkMatrix 2 2 (by decide)
#guard checkMatrix 2 3 (by decide)
#guard checkMatrix 3 2 (by decide)

def testFormula : InputFormula 2 2 :=
  .until #v[true,false] (.disj (.neg (.atom 0)) (.next #v[true,true] (.atom 1)))
     (.always #v[false,true] (.atom 1))

def checkRow : Bool :=
  let ids := List.finRange (2^2)
  (subsets (List.finRange 2)).all fun letter =>
    (bits (2^2)).all fun reply =>
      [false,true].all fun b =>
        let R := fun i (x : Code 2 2) => (⟨reply i != x.1,x.2.decode.nodeCount⟩ : Bill Bool)
        let t := Weighted.row (k := 2) (by decide) ids letter R b testFormula
        t.out == eval (k := 2) (by decide) (fun a => letter.contains a) (fun i x => (R i x).out) b testFormula &&
        t.probes ≤ testFormula.decode.nodeCount *
          Weighted.nodeCost 2 2 (2^2) testFormula.decode.nodeCount
#guard checkRow
end ATL.TreeAutomaton.Eval.Weighted.Tests
