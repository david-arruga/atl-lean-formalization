import ATL.Encoding.ArrivalCommonRadixReadback

/-! Separate the widened start and identity directory from the references
that must be copied verbatim, including duplicates. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Front
open Slices

def targets (x : GameInput) := (parts x).flatMap Part.dest

theorem identityPrefix (x : GameInput) :
    Preamble.output x = Writer.headers x.players.val x.atoms.val (output x).states.val
      x.states.val ++ (Field.dest (output x).states.val).bits (output x).start ++
      Preamble.ids x.states.val := by
  rw [← Direct.first_eq]
  have aux {a b : Nat} (i : Fin a) (j : Fin b) (h : a = b) (e : i.val = j.val) :
      Preamble.bits (Pilot.pair x.players.val x.atoms.val) x.states.val i =
      Preamble.bits (Pilot.pair x.players.val x.atoms.val) x.states.val j := by
    subst b
    rw [Fin.ext e]
  exact aux (Preamble.pointId x) (Direct.first x) (congrArg Subtype.val (capacity_eq x)) rfl

theorem factor (g : Bare.Game) :
    Writer.preamble (Bare.table g) =
      Preamble.output (Bare.attach g) ++ targets (Bare.attach g) := by
  rw [identityPrefix,List.append_assoc _ (Preamble.ids _)]
  rw [show Preamble.ids (Bare.attach g).states.val ++ targets (Bare.attach g) =
    Slices.references (Bare.attach g).states.val (parts (Bare.attach g)) from rfl, Slices.copied]
  rfl

end ATL.Encoding.Listed.Forward.Common.Restricted.Front
