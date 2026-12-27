import ATL.Complexity.ATSCheckedTree

/-! The exact syntax domain of the listed decision procedure.
A parsed source may still violate singleton validity. -/
namespace ATL.Complexity.ATSPromise.Checked
open Encoding Listed ATSRetained.Family

def TreeAt (k p : Block.Positive) (w : Word) :=
  ∃ f : InputFormula k.val p.val, w = putTree f []

theorem atEnd (g : Wire.Frame) (r : Word) :
    let w := Wire.frame.bits g ++ r
    TreeAt (players w) (atoms w) (tailBits w) ↔ TreeAt g.players g.atoms r := by
  obtain ⟨_,a,b,_,e⟩ := onFrame g r
  dsimp only
  rw [a,b,e]

theorem parseIff (w : Word) : (Wire.decode w).isSome = true ↔
    (Wire.frame.run w).1.isSome = true ∧ TreeAt (players w) (atoms w) (tailBits w) := by
  rw [success,Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,h⟩
    rw [(Wire.decode_iff ..).mp h,Wire.encode]
    exact ⟨⟨_,_,rfl⟩,(atEnd _ _).mpr ⟨s.formula,rfl⟩⟩
  · rintro ⟨⟨g,r,rfl⟩,h⟩
    obtain ⟨f,rfl⟩ := (atEnd g r).mp h
    exact ⟨⟨g.players,g.atoms,g.states,g.start,g.rows,f⟩,(Wire.decode_iff ..).mpr rfl⟩

theorem parsedBit {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) :
    Bit C (fun x => (Wire.decode (w x)).isSome) := by
  obtain ⟨b,k,p,_,r⟩ := checkedFrame h
  apply Test.toBit
  simp only [parseIff]
  exact (Test.bit b).both (Syntax.tree k p (fun x => (atoms (w x)).property) r)

end ATL.Complexity.ATSPromise.Checked
