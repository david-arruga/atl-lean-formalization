import ATL.Complexity.ImplicitCellParse

/-! On malformed words every round rejects. On valid words all hypothetical histories use the same test. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
namespace Rule
variable (R : Rule)

def task (w h z y : Word) (r : Nat) :=
  ∃ s, Wire.decode w = some s ∧ body R s h z y r

theorem taskTest {X : Type} {C : Context X} {w h z y : X → Word} {r : X → Nat}
    (clock : Num C C.size) (u : Emit C w) (d : Emit C h) (a : Emit C z) (o : Emit C y) (n : Num C r) :
    Test C (fun x => task R (w x) (h x) (z x) (y x) (r x)) := by
  let ok := fun x => (Wire.decode (w x)).isSome = true
  let f := Subtype.val (p:=ok)
  let s := fun t => (Wire.decode (w (f t))).get t.property
  have b : Test C ok := Test.bit (parsedBit u)
  have e (t) : Wire.decode (w (f t)) = some (s t) := (Option.some_get _).symm
  have q (t) : wire (s t) = w (f t) := ((Wire.decode_iff ..).mp (e t)).symm
  have g : Emit (restrict C ok) (fun t => wire (s t)) := by
    simpa only [q] using reindex f u
  have v : View (restrict C ok) s := Access.frame g
  have t := bodyTest R (s:=s) v g (reindex f d) (reindex f a) (reindex f o) (reindex f n)
  have l := guarded clock b (q:=fun x => task R (w x) (h x) (z x) (y x) (r x)) (t.iff (by
    intro x
    unfold task
    rw [e x]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨j,d,h⟩; cases d; exact h⟩))
  exact l.iff (by
    intro x
    exact ⟨And.right,fun t => ⟨by obtain ⟨s,e,_⟩ := t; exact Option.isSome_iff_exists.mpr ⟨s,e⟩,t⟩⟩)

end Rule

end ATL.Complexity.Implicit.Cells
