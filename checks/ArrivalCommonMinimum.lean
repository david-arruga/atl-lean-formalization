import ATL.Encoding.ArrivalCommonOutputBound

namespace ATL.Checks.ArrivalCommonMinimum
open Encoding Encoding.Listed Encoding.Listed.Forward Common

def alternatives : List (List (List (Fin 3))) :=
  [[],[[]],[[0]],[[1,1]],[[2,1,1]],[[0],[1]],[[2],[],[2]]]

def trial (x y : List (List (Fin 3))) (t : List (Fin 3)) : Bool :=
  let e : Entry 2 1 3 := ⟨#v[true],t,fun i => if i.val = 0 then x else y⟩
  let c := pack (unpack e)
  let bits := Minimum.rowBits (by decide : 0 < 1) (k := 2) (u := 3)
  bits c ≤ bits e && stored c ≤ stored e &&
    (if x.isEmpty && y.isEmpty then c.targets == t else true)

#guard alternatives.all fun x => alternatives.all fun y =>
  [[],[0],[1,1],[0,1,2]].all fun t => trial x y t

/-- Inserting an unused key never lowers the bit cost, even at a width boundary. -/
def pad (d : Common.Table) : Common.Table :=
  ⟨d.players,d.atoms,d.states,⟨d.keys.val+1,Nat.succ_pos _⟩,d.start,
    fun i => (d.ref i).succ,Fin.cases (d.dict ⟨0,d.keys.property⟩) d.dict⟩

example (d : Common.Table) : Bare.expand (restore (pad d)) = Bare.expand (restore d) := by
  rfl

#guard (List.range 5).all fun n =>
  let d := compact (Common.family n)
  (Common.encode d).length < (Common.encode (pad d)).length

#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.rekey
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.physical
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.sharp
#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.obstruction
end ATL.Checks.ArrivalCommonMinimum
