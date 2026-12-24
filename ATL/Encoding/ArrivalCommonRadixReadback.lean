import ATL.Encoding.ArrivalCommonRadixHandoff

/-! Identify the emitted bits at the existing decoder boundary.
The preamble is supplied only in the equation below. The machine
generates the dictionary, and leaves the suffix on a separate tape. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Join

variable (g : Bare.Game) (u : Word)

def observed :=
  Local.after prog (2*steps g) (Local.install (boot (Bare.bits g ++ u)))

theorem tapes (v r : Word) :
    ((observed g u).tapes.out = Physical.place v ∧
      (observed g u).tapes.right = Physical.place r) ↔
      v = Source.dictionaryBits g ∧ r = u := by
  rw [observed,(physical u g).1]
  change (Physical.place (Source.dictionaryBits g) = Physical.place v ∧
    Physical.place u = Physical.place r) ↔ _
  constructor
  · exact fun ⟨a,b⟩ => ⟨Physical.injective a.symm,Physical.injective b.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩

theorem readback (v r : Word) (out : (observed g u).tapes.out = Physical.place v)
    (tail : (observed g u).tapes.right = Physical.place r) :
    let a := Writer.preamble (Bare.table g)
    a ++ v = encode (compact g) ∧
    Common.read ((a ++ v) ++ r) = some (compact g,u) ∧
    Restricted.write (Bare.bits g ++ u) = some (a ++ v,r) := by
  obtain ⟨e,h⟩ := (tapes g u v r).mp ⟨out,tail⟩
  subst v r
  intro a
  have eq : a ++ Source.dictionaryBits g = encode (compact g) := rfl
  rw [eq,write_eq]
  exact ⟨rfl,(Common.read_iff ..).mpr rfl,rfl⟩

end ATL.Encoding.Listed.Forward.Common.Restricted.Join
