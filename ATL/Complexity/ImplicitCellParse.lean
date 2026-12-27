import ATL.Complexity.ImplicitCellDispatch

/-! The full six-tag suffix must consume the entire word. Guarded frames are total by construction. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSPromise.Checked (TreeAt players atoms success)
theorem atEnd (g : Guarded.Input) (r : Word) :
    let w := Wire.frame.bits g ++ r
    TreeAt (players w) (atoms w) (Validate.tailOf w) ↔ TreeAt g.players g.atoms r := by
  obtain ⟨_,a,b,_,e⟩ := Validate.onFrame g r
  dsimp only
  rw [a,b,e]

theorem parseIff (w : Word) : (Wire.decode w).isSome = true ↔
    (Wire.frame.run w).1.isSome = true ∧ TreeAt (players w) (atoms w) (Validate.tailOf w) := by
  rw [success,Option.isSome_iff_exists]
  constructor
  · rintro ⟨s,h⟩
    rw [(Wire.decode_iff ..).mp h,Wire.encode]
    exact ⟨⟨_,_,rfl⟩,(atEnd _ _).mpr ⟨s.formula,rfl⟩⟩
  · rintro ⟨⟨g,r,rfl⟩,h⟩
    obtain ⟨f,rfl⟩ := (atEnd g r).mp h
    exact ⟨⟨g,f⟩,(Wire.decode_iff ..).mpr rfl⟩

theorem parsedBit {X : Type} {C : Context X} {w : X → Word} (h : Emit C w) :
    Bit C (fun x => (Wire.decode (w x)).isSome) := by
  obtain ⟨b,k,p,_,r⟩ := Validate.checkedFrame h
  apply Test.toBit
  simp only [parseIff]
  exact (Test.bit b).both (Syntax.tree k p (fun x => (atoms (w x)).property) r)

end ATL.Complexity.Implicit.Cells
