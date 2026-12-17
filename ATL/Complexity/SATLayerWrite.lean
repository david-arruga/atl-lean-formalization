import ATL.Complexity.SATDirectionLayer

/-! Append a fresh witness bit even when the previous layer was false.
Only the original live bank can veto a write. -/
namespace ATL.Complexity.SATLayerWrite
open SATTypeBits Encoding SATCanvas SATSnapshot SATBankTape DecisionLink TickPath

def machine (b : Bool) : Machine 4 space where
  start := 0
  answer q := if q == 3 then some true else none
  transition q z :=
    let d := digitAt z
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if marked d then ⟨1,z,.left⟩
      else ⟨2,replace z (pair (old d) b),.right⟩
    else if marked d then ⟨2,z,.right⟩ else ⟨3,z,.stay⟩

variable (x : FormulaInput) (w v d : Word) (b : Bool)
local notation "s" => atRow x w v d

theorem outward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) :
    Path (machine b) ⟨1,cell 0,s⟩ j ⟨1,cell j,s⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have a : Path (machine b) ⟨1,cell j,s⟩ 1 ⟨1,cell j+(-1),s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl (by simp [machine,prior x w v d j le lt])
    rw [show cell (j+1) = cell j+(-1) by unfold cell; omega]
    exact join (ih (by omega)) a

theorem inward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) :
    Path (machine b) ⟨2,cell j+1,s⟩ j ⟨2,-3,s⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have a : Path (machine b) ⟨2,cell j,s⟩ 1 ⟨2,cell j+1,s⟩ :=
      InputCursor.unchanged (m := .right) rfl rfl (by simp [machine,prior x w v d j le lt])
    rw [show cell (j+1)+1 = cell j by unfold cell; omega,Nat.add_comm j 1]
    exact join a (ih (by omega))

theorem call (h : d.length < v.length) :
    Call (machine b) (-3) s (2*d.length+3) true (-3) (atRow x w v (d ++ [b])) := by
  have start : Path (machine b) ⟨0,-3,s⟩ 1 ⟨1,cell 0,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have set : Path (machine b) ⟨1,cell d.length,s⟩ 1
      ⟨2,cell d.length+1,atRow x w v (d ++ [b])⟩ := by
    rw [atRow,atRow,SATSnapshot.append _ _ _ h]
    apply edit x w (by unfold cell; omega) rfl
    have eq := SATBankTape.cursor x w v d h
    unfold atRow at eq
    simp [machine,eq,old,marked]
  let z := atRow x w v (d ++ [b])
  have last : Path (machine b) ⟨2,-3,z⟩ 1 ⟨3,-3,z⟩ :=
    InputCursor.unchanged (m := .stay) rfl rfl (by simp [machine,z,head,marked])
  rw [show 2*d.length+3 = 1+d.length+(1+(d.length+1)) by omega]
  exact ⟨_,join (join start (outward x w v d b (by omega) _ (Nat.le_refl _)))
    (join set (join (inward x w v (d ++ [b]) b (by simp; omega) _ (by simp)) last)),rfl⟩

end ATL.Complexity.SATLayerWrite
