import ATL.Complexity.ATSCheckedFrameRead

namespace ATL.Complexity.ATSPromise.Checked.Tests
open Encoding Listed

private def p := (Field.dest 3).list
private def endBits : Word := [true,false,true]
private def exactField {A : Type} (f : Field A) (rest : Word → Word) (x : A) :=
  let w := f.bits x ++ endBits
  (f.run w).1.isSome && rest w == endBits

#guard exactField p (afterProposal 3) []
#guard exactField p (afterProposal 3) [2,0,2]
#guard !(p.run []).1.isSome
#guard !(p.run [true,true]).1.isSome
#guard !(p.run (putHeader 1 [true])).1.isSome
#guard !(p.run (putHeader 1 [true,true])).1.isSome
#guard !(p.run (putHeader 2 (putIndex (2 : Fin 3) [false]))).1.isSome
#guard (p.run [false,true,true]).1.isSome
#guard exactField (Wire.menu 3) (afterMenu 3) ⟨[[],[0,2,2]],by decide⟩
#guard !((Wire.menu 3).run [false]).1.isSome
#guard !((Wire.menu 3).run (putHeader 2 (putHeader 0 []))).1.isSome
#guard !((Wire.menu 3).run (putHeader 1 (putHeader 1 [true,true]))).1.isSome

private def rowSample : Listed.Row 1 1 3 :=
  ⟨#v[false],fun _ => [[],[0,2,2]],by intro; decide⟩
private def frameSample : Wire.Frame :=
  ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨3,by decide⟩,2,fun _ => rowSample⟩
private def raw := Wire.frame.bits frameSample
#guard exactField Wire.frame tailBits frameSample
#guard (Wire.frame.run raw).1.isSome
#guard !(Wire.frame.run raw.dropLast).1.isSome
#guard !(Wire.frame.run []).1.isSome
#guard !(Wire.frame.run (false :: raw)).1.isSome
#guard !(Wire.frame.run (putHeader 1 (putHeader 1 (putHeader 3 [true,true])))).1.isSome
#guard tailBits (raw ++ [false,true]) == [false,true]
#guard Skip.pastActions 3 2 (Skip.proposals (q:=3) [[],[1,2]] ++ endBits) == endBits
#guard Skip.pastMenus 3 0 endBits == endBits
#guard Skip.pastRows 1 1 3 0 endBits == endBits

example (q : Nat) (w : Word) (h : (((Field.dest q).list.run w).1).isSome = true) :
    ∀ i : Fin (Count.amount w),
      (Destination.result q (offset q i.val (Count.rest w))).isSome = true :=
  ((proposalIff q w).mp h).2

end ATL.Complexity.ATSPromise.Checked.Tests
