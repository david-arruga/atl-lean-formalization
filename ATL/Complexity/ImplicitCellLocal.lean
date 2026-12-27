import ATL.Complexity.ImplicitCellQuery

/-! Materialize the queried region from the reply history and the team from the actual suffix. -/
namespace ATL.Complexity.Implicit.Cells
open Encoding ATSPromise ATSRetained.Family

open ATSCell (base slot span state layer remaining iteration bit team region bitRead code
  space unpack earlierChild earlierRound spare cut separate indexValue)
variable {X : Type} {C : Context X} {s : X → Source} {w h z y : X → Word}
  {m j b : X → Nat} {i : (x : X) → Fin (s x).states.val}

theorem localTest (v : View C s) (c : Emit C w) (a : Emit C z) (o : Emit C y) (u : Emit C h)
    (r : Num C (fun x => rad (s x))) (d : Num C m) (e : Num C j)
    (l : Num C (fun x => (i x).val)) :
    Test C (fun x => query (s x) (h x) (w x) (z x) (y x) (i x) (m x) (j x)) := by
  have t := v.atRow (i:=i) l
  have g := (Access.columns (r:=fun x => (s x).rows (i x)) v.atoms t).2
  have mask := Access.emitColumn (u:=fun x => team (s x).players.val (w x)) v.players
    (bitRead (lift v.players c) (index v.players))
  have q := v.states
  have goal := Access.emitColumn (u:=fun x => region (s x).states.val (rad (s x)) (m x) (j x) (h x))
    q (bitRead (lift q u) (code (lift q r) (lift q d) (lift q e) (index q)))
  exact Test.bit (Access.value (r:=fun x => (s x).rows (i x))
    (c:=fun x => Access.column (team _ (w x)))
    (goal:=fun x => Access.column (region _ (rad (s x)) (m x) (j x) (h x)))
    v.players v.states (fun x => (s x).players.property) (fun x => (s x).states.property)
    g mask a o goal)

end ATL.Complexity.Implicit.Cells
