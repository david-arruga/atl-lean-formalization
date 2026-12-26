import ATL.Complexity.ATSClauseCNFWriter
import ATL.Encoding.GuardedCube

/-! Compare the two truth tables on small instances. These diagnostic
enumerations are independent of the indexed transformation. -/
namespace ATL.Complexity.ATSClauses.CNF.Tests
open Encoding.Guarded
variable {m : Nat}

private def empty : Form 0 := []
private def impossible : Form 0 := [[]]
private def clash : Form 1 := [[(0,true)],[(0,false)]]
private def long : Form 2 :=
  [[(1,false),(0,true),(0,false),(1,false),(1,true)],[(0,false)]]
private def sparse : Form 1000000000 := [[(999999999,false),(0,true)]]

private def source (f : Form m) : Bool :=
  (Cube.vertices m).any fun v => f.all fun c => c.any fun l => v l.1 == l.2

private def result (f : Form m) : Bool :=
  let x := (writer f).out
  (Cube.vertices (variables f)).any fun v =>
    (List.finRange (count f)).all fun j =>
      (List.finRange 3).any fun i =>
        let l := x.clause j i
        v l.1 == l.2

private def variants : List (List (Lit 1)) :=
  let a : List (Lit 1) := [(0,true),(0,false)]
  [] :: (a.map fun l => [l]) ++ (a.flatMap fun l => a.map fun k => [l,k])

#guard variants.length == 7
#guard variants.all fun c => variants.all fun d => source [c,d] == result [c,d]
#guard count empty == 1
#guard variables empty == 1
#guard (writer empty).cost == 17
#guard result empty
#guard count impossible == 3
#guard !result impossible
#guard (writer impossible).cost == 47
#guard count clash == 7
#guard variables clash == 6
#guard !result clash
#guard ((writer clash).out.clause ⟨0,by decide⟩ 0).1.val == 1
#guard ((writer clash).out.clause ⟨3,by decide⟩ 0).1.val == 3
#guard (shape long).out == (8,11)
#guard (writer long).cost == 185
#guard result long
#guard (writer sparse).cost == 83
#guard ((writer sparse).out.clause ⟨1,by decide⟩ 1).1.val == 999999999

example : ¬ Satisfiable (writer impossible).out := by
  rw [writer_correct]
  rintro ⟨v,h⟩
  obtain ⟨_,bad,_⟩ := h [] (.head _)
  exact List.not_mem_nil bad

example : Satisfiable (writer empty).out := by
  rw [writer_correct]
  exact ⟨fun _ => false,by simp [empty,Holds]⟩

end ATL.Complexity.ATSClauses.CNF.Tests
