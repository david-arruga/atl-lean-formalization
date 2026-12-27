import ATL.Complexity.ImplicitCell

/-! A local strategic request is a pair of fixed-length blocks, even when the history is hypothetical. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
def query (s : Source) (h c x y : Word) (i : Fin s.states.val) (m j : Nat) :=
  Access.resultBit (s.rows i) (Access.column (team _ c))
    (Access.column (region _ (rad s) m j h)) x y = true

theorem queryIff (s : Source) (h r : Word) (c : Mask s) (i : Fin s.states.val) (m j : Nat) {n : Nat} (l : rad s ≤ n) :
    Both n (fun x y => query s h (c.toList ++ r) x y i m j) ↔
      s.model.cpre (InputFormula.members c)
        (fun t => bit h (slot (rad s) m j t.val) = true) i := by
  let mask : Fin s.players.val → Bool := fun a => c[a.val]
  let u := region s.states.val (rad s) m j h
  have a : Access.column (team s.players.val (c.toList ++ r)) = c := by
    ext j l
    simp [Access.column,team,bit,List.getElem?_append_left,l]
  have e (x y : Word) : query s h (c.toList ++ r) x y i m j ↔
      u ((s.rows i).program.run (merge mask (profile (s.rows i).menus x)
        (profile (s.rows i).menus y))) = true := by
    rw [query,a]
    simp only [Access.resultBit,Access.column,Vector.getElem_ofFn]
    rfl
  change _ ↔ s.toInput.model.cpre (fun a => mask a = true) (fun t => u t = true) i
  rw [← predecessor]
  constructor
  · rintro ⟨x,lx,t⟩
    refine ⟨profile _ x,fun b => ?_⟩
    obtain ⟨y,d,g⟩ := padded b (Nat.le_trans (fitsAt s i) l)
    have v := (e x y).mp (t y d)
    rwa [g] at v
  · rintro ⟨a,t⟩
    obtain ⟨x,l,g⟩ := padded a (Nat.le_trans (fitsAt s i) l)
    refine ⟨x,l,fun y _ => (e x y).mpr ?_⟩
    rw [g]
    exact t _

end ATL.Complexity.Implicit.Cells
