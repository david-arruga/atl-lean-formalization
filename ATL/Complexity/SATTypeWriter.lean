import ATL.Complexity.SATTypeBits

/-! Append one decision bit to the left of the delimiter, then return
to −3. Both outcomes allow the next candidate to be considered. -/
namespace ATL.Complexity.SATTypeWriter
open Encoding SATCanvas SATTypeBits DecisionLink TickPath

def machine (b : Bool) : Machine 4 space where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z :=
    let p := TrackProduct.read 16 SATStamp.size z
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if p.1 == .blank then ⟨2,TrackProduct.pack (.input b : Symbol 16) p.2,.right⟩
      else ⟨1,z,.left⟩
    else if p.1 == .blank then ⟨3,z,.stay⟩ else ⟨2,z,.right⟩

variable (x : FormulaInput) (w v : Word) (b : Bool)
local notation "old" => tape x w v
local notation "newTape" => tape x w (v ++ [b])

theorem occupied (j : Nat) (lt : j < v.length) :
    (TrackProduct.read 16 SATStamp.size (old (cell j))).1 ≠ .blank := by
  change read x w v (cell j) ≠ _
  rw [SATTypeBits.before _ _ _ _ (by unfold cell; omega),get _ _ lt]
  simp

theorem outward (j : Nat) (le : j ≤ v.length) :
    Path (machine b) ⟨1,cell 0,old⟩ j ⟨1,cell j,old⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have step : Path (machine b) ⟨1,cell j,old⟩ 1 ⟨1,cell j + (-1),old⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp [machine,occupied x w v j le])
    rw [show cell (j+1) = cell j + (-1) by unfold cell; omega]
    exact join (ih (by omega)) step

theorem append :
    Path (machine b) ⟨1,cell v.length,old⟩ 1 ⟨2,cell v.length+1,newTape⟩ := by
  have empty : read x w v (cell v.length) = .blank := by
    rw [SATTypeBits.before _ _ _ _ (by unfold cell; omega),endCell]
  unfold SATTypeBits.read at empty
  have below : (TrackProduct.read 16 SATStamp.size (old (cell v.length))).2 =
      SATReadRows.output x (cell v.length) := by
    simp only [tape,SATTableCounter.frame,board,TrackProduct.tape,TrackProduct.unpack]
  have eq : (machine b).tick ⟨1,cell v.length,old⟩ = ⟨2,cell v.length+1,newTape⟩ := by
    have cmd : (machine b).transition 1 (old (cell v.length)) =
        ⟨2,TrackProduct.pack (.input b : Symbol 16) (SATReadRows.output x (cell v.length)),.right⟩ := by
      simp [machine,empty,below]
    have live : (machine b).answer 1 = none := rfl
    simp only [Machine.tick,live,cmd,Motion.offset,SATTypeBits.write]
  rw [← eq]
  exact step rfl

theorem inward (j : Nat) (le : j ≤ v.length) :
    Path (machine b) ⟨2,cell j+1,newTape⟩ j ⟨2,-3,newTape⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have step : Path (machine b) ⟨2,cell j,newTape⟩ 1 ⟨2,cell j+1,newTape⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl
        (by simp [machine,occupied x w (v ++ [b]) j (by simp; omega)])
    have p := join step (ih (by omega))
    rw [Nat.add_comm 1 j] at p
    rw [show cell (j+1)+1 = cell j by unfold cell; omega]
    exact p

theorem call :
    Call (machine b) (-3) old (2*v.length+3) true (-3) newTape := by
  have start : Path (machine b) ⟨0,-3,old⟩ 1 ⟨1,cell 0,old⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have blank := SATTypeBits.before x w (v ++ [b]) (-3) (by omega)
  rw [bits,if_neg (by omega)] at blank
  unfold SATTypeBits.read at blank
  have last : Path (machine b) ⟨2,-3,newTape⟩ 1 ⟨3,-3,newTape⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp [machine,blank])
  have run := join (join start (outward x w v b _ (Nat.le_refl _)))
    (join (append x w v b) (join (inward x w v b _ (Nat.le_refl _)) last))
  rw [show 2*v.length+3 = 1+v.length+(1+(v.length+1)) by omega]
  exact ⟨3,run,rfl⟩

end ATL.Complexity.SATTypeWriter
