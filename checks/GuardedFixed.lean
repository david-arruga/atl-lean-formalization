import ATL.Encoding.GuardedSparseFixed

/-! The coefficient one on table size is attained with one player.
Sparse numbering can increase tree size while reducing mentions. -/
namespace ATL.Encoding.Guarded.FixedTests
open Listed.Forward

private def count (x : Input) :=
  x.states.val + (Bare.attach (Compression.normalize x).out.explicit).game.transitionCount

private def dense : Input :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,0,fun _ =>
    ⟨#v[false],fun _ => ⟨10^40,by decide⟩,⟨[(.atom 0 1,0),(.atom 0 2,0)],0⟩⟩⟩

private def names : Sparse.Menu := ⟨[8,10^30,2,7],by decide,by decide⟩

private def single : Sparse.Source :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,0,fun _ =>
    ⟨#v[false],fun _ => names,⟨[(.atom 0 8,0),(.atom 0 8,0)],0⟩⟩⟩

private def mixed : Sparse.Source :=
  ⟨⟨2,by decide⟩,⟨1,by decide⟩,⟨2,by decide⟩,0,fun i =>
    ⟨#v[i == 0],fun _ => names,
      if i == 0 then ⟨[(.atom 0 8,1),(.atom 1 8,1),(.atom 1 99,0)],0⟩
      else ⟨[],1⟩⟩⟩

#guard count dense == 4
#guard count dense == Boundary.implicitSize dense
#guard count (Sparse.number single).out == 4
#guard count (Sparse.number single).out == Sparse.printed single
#guard Sparse.printed mixed == 7
#guard Boundary.implicitSize (Sparse.number mixed).out == 8
#guard (Compression.mentions (mixed.rows mixed.start).program (1 : Fin 2)).length == 2
#guard (Compression.mentions ((Sparse.number mixed).out.rows mixed.start).program (1 : Fin 2)).length == 1
#guard count (Sparse.number mixed).out == 7

example : count dense ≤ (Boundary.implicitSize dense)^1 :=
  Compression.tableFixed dense (by decide)
example : count (Sparse.number mixed).out ≤ (Sparse.printed mixed)^2 :=
  Sparse.tableFixed mixed (by decide)

end ATL.Encoding.Guarded.FixedTests
