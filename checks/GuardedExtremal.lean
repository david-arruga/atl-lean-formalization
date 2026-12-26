import ATL.Encoding.GuardedNamedWorst

namespace ATL.Encoding.Guarded.ExtremalTests
open Listed.Forward

private def count (x : Input) :=
  (Bare.attach (Compression.normalize x).out.explicit).game.transitionCount

#guard ((List.range 10).drop 2).map Minimum.cap == [1,1,2,3,5,9,17,33]
#guard Boundary.implicitSize (Veto.source (k:=1) 0 (by decide)) == 5
#guard count (Veto.source (k:=1) 0 (by decide)) == 3
#guard count (Veto.source (k:=4) 0 (by decide)) == 17
#guard count (Veto.source (k:=4) 5 (by decide)) == 22
#guard count (Veto.source (k:=8) 0 (by decide)) == 257
#guard choose (fun _ => 1) (Fin.last 5) (Veto.tests 4 (List.finRange 3)) == Fin.last 5
#guard choose (fun i => if i == 2 then 0 else 1) (Fin.last 5) (Veto.tests 4 (List.finRange 3)) == 0
#guard Boundary.implicitSize (Priority.source (k:=3) 2 (by decide)) == 20
#guard count (Priority.source (k:=3) 2 (by decide)) == 33
#guard count (Priority.source (k:=2) 0 (by decide)) == 1
#guard (Priority.dispatch 3 2).rules.length == 6
#guard (Priority.options 3 2).map (fun u => (Priority.tag u).val) == [1,2,3,4,5,6]
#guard choose (fun _ => 2) 0 (Priority.dispatch 3 2).rules == 0
#guard choose (fun i => if i == 0 then 2 else 1) 0 (Priority.dispatch 3 2).rules == 4
#guard (Minimum.interval ⟨4,by decide⟩).names == [0,1,2,3]

example : ¬ (∀ x : Input, Boundary.implicitSize x = 12 →
    Minimum.Fits x.players.property x.model 256) :=
  mt (Minimum.worst 12 256 (by decide)).mp (by decide)

example : ∀ x : Sparse.Source, Sparse.printed x = 12 →
    Minimum.Fits x.players.property (Sparse.model x.rows) 257 :=
  (Minimum.named_worst 12 257 (by decide)).mpr (by decide)

end ATL.Encoding.Guarded.ExtremalTests
