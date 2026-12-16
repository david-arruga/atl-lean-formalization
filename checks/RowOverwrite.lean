import ATL.Encoding.RegionPass

/-! A descending X pass cannot simply replace each source bit with the
answer just obtained. The second row read observes the first update. -/
namespace ATL.Checks.RowOverwrite
open Encoding RegionPass

def coalition : Vector Bool 1 := #v[true]

def game : GameInput where
  players := ⟨1,by decide⟩
  atoms := ⟨1,by decide⟩
  states := ⟨2,by decide⟩
  start := 0
  rows s :=
    { labels := #v[s == 1]
      menus := fun _ => ⟨1,by decide⟩
      next := fun _ => if s == 0 then 1 else 0 }
  formula := .next coalition (.atom 0)

def source : Report 2 := ⟨#v[false,true],0,0⟩
def update (r : Report 2) (s : Fin 2) : Report 2 :=
  { r with bits := Vector.ofFn fun j =>
      if j = s then atS (RegionPass.next game coalition r) s else atS r j }

def sequential := update (update source 1) 0

theorem mismatch :
    (RegionPass.next game coalition source).bits.toList = [true,false] ∧
    sequential.bits.toList = [false,false] ∧
    atS (RegionPass.next game coalition source) game.start ≠ atS sequential game.start := by
  decide

theorem semantic : game.game.toModel.Satisfies game.formula.decode game.start ∧
    atS sequential game.start = false := by
  rw [← GameInput.check_correct]
  decide

end ATL.Checks.RowOverwrite
