import ATL.Encoding.GuardedSharp

/-! The normalized table can reach the bound when one location
tests each player once and all other locations only have fallbacks.
Replacing a legal test by an unavailable one lowers the count. -/
namespace ATL.Encoding.Guarded.SharpTests
open Listed.Forward

private def count (x : Input) :=
  (Bare.attach (Compression.normalize x).out.explicit).game.transitionCount

private def family (v : Nat) : Sparse.Source :=
  ⟨⟨3,by decide⟩,⟨1,by decide⟩,⟨4,by decide⟩,0,fun i =>
    ⟨#v[i == 0],fun _ => ⟨[22,4,0],by decide,by decide⟩,
      if i == 0 then ⟨[(.atom 0 4,1),(.atom 1 4,2),(.atom 2 v,3)],0⟩
      else ⟨[],i⟩⟩⟩

private def profiles (v : Nat) := count (Sparse.number (family v)).out

#guard count (Boundary.constant 200 5000) == 1
#guard Sparse.printed (family 4) == 11
#guard Sparse.profileCap (family 4) == 2^3+3
#guard profiles 4 == Sparse.profileCap (family 4)
#guard profiles 99 == 2^2+3
#guard profiles 99 < Sparse.profileCap (family 99)
#guard Boundary.implicitSize (Sparse.number (family 99)).out == 12

end ATL.Encoding.Guarded.SharpTests
