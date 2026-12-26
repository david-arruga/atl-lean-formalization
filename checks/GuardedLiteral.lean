import ATL.Encoding.GuardedLiteral

/-! Inspect a first halt and then recover the literal rows from the
output tape without using the mathematical dictionary for reading. -/
namespace ATL.Encoding.Guarded.LiteralTests
open Listed Listed.Forward Listed.Wire Listed.Wire.Pull.Project.Expand
open Compression

private def two : Input :=
  ⟨⟨2,by decide⟩,⟨2,by decide⟩,⟨2,by decide⟩,1,fun i =>
    ⟨#v[i == 0,i == 1],fun _ => ⟨1000000,by decide⟩,
      if i == 0 then ⟨[(.atom 0 999999,1)],0⟩
      else ⟨[(.neg (.atom 1 1000000),1),(.top,0)],0⟩⟩⟩

private def check (x : Input) : Bool := Id.run do
  let t := Full.duration x.explicit
  let m := Full.execute (t-1) (Full.start x.write.out)
  let z := Full.tick m
  if Full.halt m || !Full.halt z then return false
  let tape := z.back.work.input
  let target := prefixOf (Bare.expand (Bare.table x.explicit))
  let ref := frame.bits target
  if tape.head != ref.length || tape.cells 0 != none || tape.cells (tape.head+1) != none then
    return false
  let ns := List.range ref.length
  let w := ns.filterMap fun i : Nat => tape.cells ((i : Int)+1)
  if w != ref then return false
  let some (out,[]) := (frame.run w).1 | return false
  return frame.bits out == w && out.start.val == target.start.val &&
    out.states.val == x.states.val + (Bare.attach x.explicit).game.transitionCount

#guard (normalize two).out.start.val == 1
#guard (Bare.attach (normalize two).out.explicit).game.transitionCount == 3
#guard (Bare.table (normalize two).out.explicit).states.val == 5
#guard ((Bare.table (normalize two).out.explicit).keys.val == 2)

#guard check (Boundary.constant 0 0)
#guard check (normalize two).out

#print axioms Compression.literalDirect
#print axioms Compression.literal

end ATL.Encoding.Guarded.LiteralTests
