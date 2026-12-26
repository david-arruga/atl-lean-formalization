import ATL.Complexity.ATSSATProof

namespace ATL.Complexity.ATSSAT.Tests
open Encoding ATSClauses.Binary
private def one := printForm [fun _ => ([],true)]
private def bad := printForm [fun _ => ([],true),fun _ => ([],false)]
private def two := printForm [fun _ => ([],true),fun _ => ([false],false)]
#guard solve [false]
#guard !solve []
#guard !solve [false,true]
#guard solve one
#guard !solve bad
#guard solve two
#guard (check one [true,false,false]).out
#guard !(check one [false,true,true]).out
#guard !(check bad [true,true,true,false,false,false]).out
#guard (check two [true,false,false,false,true,true]).out
#guard !(check two [true,false,false,true,true,true]).out
#guard !(check (one ++ [true]) [true]).out
#guard (check two two).cost ≤ 138*(two.length+4)^2
example : Yes one := sound one [true] (by decide)
example : ¬ Yes bad := fun h => (by decide : solve bad ≠ true) ((solve_iff bad).mpr h)
end ATL.Complexity.ATSSAT.Tests
