import ATL.Encoding.RelationSweepStage

namespace ATL.Encoding.Listed.Relation.VM.Sweep
open RelationCheck

variable {q r p N : Nat}

def size (N : Nat) := N*(Nest.menuSize N+1)
def moveCost (N : Nat) := 2*(2*(Nest.menuSize N+1)+1)
def resetBound (N : Nat) := 2*(2*size N+1+(2*N+1)+1)
def cellCost (N : Nat) := Cell.clock N+1+(moveCost N+1)+1
def lineCost (N : Nat) := N*cellCost N+1 + (resetBound N+1+(moveCost N+1)) + 1
def budget (N : Nat) := N*lineCost N+1 + (resetBound N+1+10)

theorem recordSize {xs : Menu (Fin q)} (hq : q ≤ N) (hx : Fits xs N) :
    (Rows.record xs).length ≤ Nest.menuSize N+1 := by
  change (Nest.body (Nest.erase xs) ++ [false]).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add_right (Nest.sizeMenu hq hx) 1

theorem move_le {xs : Menu (Fin q)} (hq : q ≤ N) (hx : Fits xs N) :
    Cursor.moveTime xs ≤ moveCost N := by
  have g := recordSize hq hx
  unfold Cursor.moveTime moveCost
  omega

variable {X : Table q p} {Y : Table r p}

theorem size_le (hq : q ≤ N) (hx : ∀ i, Fits (X.menu i) N) : (Rows.menus X).length ≤ size N := by
  have g := Nest.each_le (fun i => (Rows.record (X.menu i)).length) (List.finRange q)
    (Nest.menuSize N+1) (by rwa [List.length_finRange] : (List.finRange q).length ≤ N)
    (fun i _ => recordSize hq (hx i))
  rw [Rows.menus,List.length_flatMap]
  exact Nat.le_of_succ_le_succ g

theorem reset_le (hq : q ≤ N) (hx : ∀ i, Fits (X.menu i) N) : resetCost X ≤ resetBound N := by
  have g := size_le hq hx
  rw [resetCost,Cursor.resetTime,List.length_reverse,resetBound]
  omega

theorem bound (back : Bool) (hq : q ≤ N) (hr : r ≤ N)
    (hx : ∀ i, Fits (X.menu i) N) (hy : ∀ j, Fits (Y.menu j) N) :
    time back X Y ≤ budget N := by
  have a := reset_le hq hx
  have b := reset_le hr hy
  rw [time,budget]
  apply Nat.add_le_add _ (by omega)
  apply Nest.each_le _ _ _ (by simpa)
  intro i _
  have g := move_le hq (hx i)
  rw [rowCost,lineCost]
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (by omega)
  apply Nest.each_le _ _ _ (by simpa)
  intro j _
  have t := Cell.upper back X Y (i,j) N hq hr (hx i) (hy j)
  have f := move_le hr (hy j)
  rw [cost,cellCost]
  omega

end ATL.Encoding.Listed.Relation.VM.Sweep
