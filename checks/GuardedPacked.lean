import ATL.Encoding.GuardedPackedGame

namespace ATL.Encoding.Guarded.Packed.Tests
private def d : Menus 2 := fun i =>
  if i == 0 then ⟨2,by decide⟩ else ⟨3,by decide⟩

private def destinations : List (Fin 6) := [0,1,2,3,4,5]
private def ids (j : Joint d) := 3 * (j 0).val + (j 1).val
private def unpack (xs : List (Fin 6)) :=
  ((prepare d xs).out.map fun zs => zs.map fun (j,v) => (ids j,v.val))
private def source (xs : List (Fin 6)) : Data 2 1 6 := ⟨#v[true],d,xs⟩

#guard unpack destinations == some [(0,0),(1,1),(2,2),(3,3),(4,4),(5,5)]
#guard unpack (destinations.reverse) == some [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
#guard unpack (0::destinations) == none
#guard unpack destinations.tail == none
#guard unpack [] == none
#guard unpack (List.replicate 6 3) == some [(0,3),(1,3),(2,3),(3,3),(4,3),(5,3)]
#guard (convert (source destinations) 0).out.isSome
#guard (convert (source destinations.tail) 0).out.isNone
#guard (convert (source (destinations ++ [0])) 0).out.isNone
#guard (convert (k := 1) (p := 1) (q := 1) ⟨#v[true],fun _ => ⟨1,by decide⟩,[0]⟩ 0).out.isSome
#guard ((convert (source destinations) 0).out.map fun r =>
  (fullProfiles r.menus).map r.program.run) == some destinations

private def gameRows (i : Fin 6) :=
  source (if i == 4 then destinations.tail else destinations)
#guard ((build gameRows).out.map Option.isSome) == [true,true,true,true,false,true]
#guard (build gameRows).cost ≤ (unitPrice 2 + 4) * bare gameRows
#guard (List.range 10).all fun n =>
  let r := source (List.replicate n 0)
  ((convert r 0).out.isSome == (n == 6)) &&
    (convert r 0).cost ≤ unitPrice 2 * 7

end ATL.Encoding.Guarded.Packed.Tests
