import ATL.Encoding.GuardedReverse

namespace ATL.Encoding.Guarded.Active.Tests

private def mixed : Menus 5 := fun a =>
  if a == 1 then ⟨3,by decide⟩ else if a == 3 then ⟨2,by decide⟩ else ⟨1,by decide⟩

private def rs (i : Fin 6) : GameRow 5 1 6 where
  labels := #v[i == 0]
  menus := mixed
  next j := ⟨2*(j 1).val+(j 3).val,by
    have e : (j 1).val < 3 := (j 1).isLt
    have f : (j 3).val < 2 := (j 3).isLt
    omega⟩

private def source (ts : List (Fin 6)) : Packed.Data 5 1 6 := ⟨#v[true],mixed,ts⟩
private def guards := (generate mixed 5 (Nat.le_refl _)).out
private def accepts (g : Guard 5) :=
  (fullProfiles mixed).filterMap fun u =>
    if g.eval (values u) then some ((rs 0).next u).val else none

#guard count mixed == 2
#guard entries mixed == 6
#guard (Packed.pack (rs 0)).dest == [0,1,2,3,4,5]
#guard guards.length == 6
#guard guards.all (fun g => g.size == 5)
#guard guards.map accepts == [[0],[1],[2],[3],[4],[5]]
#guard (convert (source [0,1,2,3,4]) 0).out.isNone
#guard (convert (source [0,1,2,3,4,5,0]) 0).out.isNone
#guard (convert (source [0,1,2,3,4,5]) 0).out.isSome
#guard (build (Packed.packed rs)).out.all Option.isSome
#guard Active.mass rs == 42
#guard Active.implicit rs == 192
#guard (build (Packed.packed rs)).cost ≤ 9*5*6 + (6*2+33)*42+2

private def forced : Menus 150 := fun _ => ⟨1,by decide⟩
#guard count forced == 0
#guard (generate forced 150 (Nat.le_refl _)).cost == 1054
#guard (generate forced 150 (Nat.le_refl _)).out.map Guard.size == [1]
#guard (generate (Cube.binary 7) 7 (Nat.le_refl _)).out.length == 128
#guard (generate (Cube.binary 7) 7 (Nat.le_refl _)).out.all (fun g => g.size == 15)

example : ¬ Uniform 25 5 := fun h =>
  (by decide : ¬ 25*(Nat.log2 25+1) ≤ 24*5) (lower 25 5 (by decide) h)

example : Uniform 25 250 := upper 25

end ATL.Encoding.Guarded.Active.Tests
