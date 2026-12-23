import ATL.Encoding.ArrivalCommonOnline
namespace ATL.Checks.ArrivalCommonNormalized
open Encoding Encoding.Listed Encoding.Listed.Forward Common Minimum LinearOutput

def reverse3 (i : Fin 3) : Fin 3 := ⟨2-i.val,by omega⟩
def src : List (List (Fin 3)) := [[0,2],[1]]
def dst : List (List (Fin 3)) := [[1,1],[2,2,0],[0,2]]
def image := Sets.moves ((Sets.moves src).map (List.map reverse3))

example : image.Perm (Sets.moves dst) := by decide
example : ¬ image.Perm (Sets.moves ([0]::dst)) := by decide
example : ¬ image.Perm (Sets.moves [[1,1]]) := by decide

/-- Renaming can reverse the order within a support. -/
example : (Sets.support ([0,2] : List (Fin 3))).map reverse3 ≠
    Sets.support (([0,2] : List (Fin 3)).map reverse3) := by decide

example (g : Bare.Game) (u : Word) :
    Renamed g (Common.encode (compact g) ++ u) := by
  exact (renamed_iff _ _).mpr ⟨_,u,(read_iff ..).mpr rfl,⟨Match.original g⟩⟩

example : distance [] = 0 ∧ distance [false] = 1 ∧ distance [true,true] = 2 := by decide
example : Marker.ticks [] = 1 ∧ Marker.ticks [true] = 2 ∧
    Marker.ticks [true,false] = 3 ∧ Marker.ticks [true,false,true] = 5 := by decide

#print axioms ATL.Encoding.Listed.Forward.Common.Minimum.renamed_obstruction
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.Marker.optimal
#print axioms ATL.Encoding.Listed.Forward.Common.LinearOutput.optimum
end ATL.Checks.ArrivalCommonNormalized
