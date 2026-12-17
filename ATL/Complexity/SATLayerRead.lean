import ATL.Complexity.SATLayerResult

/-! Follow the caller's processed prefix to the requested witness
slot and return its value at the delimiter without changing any cell. -/
namespace ATL.Complexity.SATLayerRead
open Encoding SATBankTape SATLayerTape SATLayerResult SATTypeBits DecisionLink TickPath
open SATBankCursor (returning halt)

def machine : Machine 6 W where
  start := 0
  answer q := if q.val < 4 then none else some (q == 4)
  transition q z :=
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if SATLayerResult.cursor z then ⟨1,z,.left⟩ else ⟨returning (value z),z,.right⟩
    else if SATLayerResult.cursor z then ⟨q,z,.right⟩ else ⟨SATBankCursor.halt (q == 2),z,.stay⟩

variable (x : FormulaInput) (p v d : Word) (s : Tape SATLayerTape.width)
local notation "a" => atRow x p v d
local notation "z" => sheet a s

theorem outward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) :
    Path machine ⟨1,cell 0,z⟩ j ⟨1,cell j,z⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have step : Path machine ⟨1,cell j,z⟩ 1 ⟨1,cell j+(-1),z⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by simp [machine,marked,prior x p v d j le lt])
    rw [show cell (j+1) = cell j+(-1) by unfold cell; omega]
    exact join (ih (by omega)) step

theorem inward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) (b : Bool) :
    Path machine ⟨returning b,cell j+1,z⟩ j ⟨returning b,-3,z⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have step : Path machine ⟨returning b,cell j,z⟩ 1 ⟨returning b,cell j+1,z⟩ :=
      InputCursor.unchanged (m := .right) (by cases b <;> rfl) rfl
        (by cases b <;> simp [machine,returning,marked,prior x p v d j le lt])
    rw [show cell (j+1)+1 = cell j by unfold cell; omega,Nat.add_comm j 1]
    exact join step (ih (by omega))

theorem probe (lt : d.length < v.length) :
    Call machine (-3) z (2*d.length+3) (value (z (cell d.length))) (-3) z := by
  let b := value (z (cell d.length))
  have start : Path machine ⟨0,-3,z⟩ 1 ⟨1,cell 0,z⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have turn : Path machine ⟨1,cell d.length,z⟩ 1 ⟨returning b,cell d.length+1,z⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl
      (by simp [machine,b,marked,SATBankTape.cursor x p v d lt,SATSnapshot.marked])
  have last : Path machine ⟨returning b,-3,z⟩ 1 ⟨SATBankCursor.halt b,-3,z⟩ :=
    InputCursor.unchanged (m := .stay) (by cases b <;> rfl) rfl
      (by cases b <;> simp [machine,returning,SATBankCursor.halt,marked,head,SATSnapshot.marked])
  rw [show 2*d.length+3 = 1+d.length+(1+(d.length+1)) by omega]
  exact ⟨_,join (join start (outward x p v d s (by omega) _ (Nat.le_refl _)))
    (join turn (join (inward x p v d s (by omega) _ (Nat.le_refl _) b) last)),by
      change machine.answer (SATBankCursor.halt b) = some b
      cases b <;> rfl⟩

end ATL.Complexity.SATLayerRead
