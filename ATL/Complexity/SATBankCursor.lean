import ATL.Complexity.SATBankTape

/-! The processed prefix serves as a cursor. Reads preserve both
versions. A write intersects the proposed answer with the old bit. -/
namespace ATL.Complexity.SATBankCursor
open Encoding SATCanvas SATTypeBits SATSnapshot SATBankTape DecisionLink TickPath

def returning (b : Bool) : Fin 6 := if b then 2 else 3
def halt (b : Bool) : Fin 6 := if b then 4 else 5

def machine (op : Option Bool) : Machine 6 space where
  start := 0
  answer q := if q.val < 4 then none else some (q == 4)
  transition q z :=
    let d := digitAt z
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if marked d then ⟨1,z,.left⟩
      else match op with
        | none => ⟨returning (old d),z,.right⟩
        | some b => ⟨2,replace z (pair (old d) (old d && b)),.right⟩
    else if marked d then ⟨q,z,.right⟩
    else ⟨halt (q == 2),z,.stay⟩

variable (x : FormulaInput) (w v d : Word) (op : Option Bool)
local notation "s" => atRow x w v d

theorem outward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) :
    Path (machine op) ⟨1,cell 0,s⟩ j ⟨1,cell j,s⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have a : Path (machine op) ⟨1,cell j,s⟩ 1 ⟨1,cell j+(-1),s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp [machine,prior x w v d j le lt])
    rw [show cell (j+1) = cell j+(-1) by unfold cell; omega]
    exact join (ih (by omega)) a

theorem inward (le : d.length ≤ v.length) (j : Nat) (lt : j ≤ d.length) (b : Bool) :
    Path (machine op) ⟨returning b,cell j+1,s⟩ j ⟨returning b,-3,s⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have a : Path (machine op) ⟨returning b,cell j,s⟩ 1 ⟨returning b,cell j+1,s⟩ :=
      InputCursor.unchanged (m := .right) (by cases b <;> rfl) rfl
        (by cases b <;> simp [machine,returning,prior x w v d j le lt])
    have p := join a (ih (by omega))
    rw [Nat.add_comm 1 j] at p
    rw [show cell (j+1)+1 = cell j by unfold cell; omega]
    exact p

theorem excursion (le : d.length ≤ v.length) (u : Word) (lo : d.length ≤ u.length)
    (hi : u.length ≤ v.length) (b : Bool)
    (action : Path (machine op) ⟨1,cell d.length,s⟩ 1
      ⟨returning b,cell d.length+1,atRow x w v u⟩) :
    Call (machine op) (-3) s (2*d.length+3) b (-3) (atRow x w v u) := by
  have start : Path (machine op) ⟨0,-3,s⟩ 1 ⟨1,cell 0,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have last : Path (machine op) ⟨returning b,-3,atRow x w v u⟩ 1
      ⟨halt b,-3,atRow x w v u⟩ :=
    InputCursor.unchanged (m := .stay) (by cases b <;> rfl) rfl
      (by cases b <;> simp [machine,returning,halt,head,marked])
  have p := join (join start (outward x w v d op le _ (Nat.le_refl _)))
    (join action (join (inward x w v u op hi _ lo b) last))
  rw [show 2*d.length+3 = 1+d.length+(1+(d.length+1)) by omega]
  exact ⟨_,p,by cases b <;> rfl⟩

theorem probe (h : d.length < v.length) :
    Call (machine none) (-3) s (2*d.length+3) v[d.length] (-3) s := by
  apply excursion x w v d none (by omega) d (by omega) (by omega)
  exact InputCursor.unchanged (m := .right) rfl rfl
    (by simp [machine,SATBankTape.cursor x w v d h,old,marked])

theorem record (b : Bool) (h : d.length < v.length) :
    Call (machine (some b)) (-3) s (2*d.length+3) true (-3)
      (atRow x w v (d ++ [v[d.length] && b])) := by
  apply excursion x w v d (some b) (by omega) _ (by simp) (by simp; omega)
  rw [atRow,atRow,SATSnapshot.append _ _ _ h]
  apply edit x w (by unfold cell; omega) rfl
  have eq := SATBankTape.cursor x w v d h
  unfold atRow at eq
  simp [machine,eq,old,marked,returning]

end ATL.Complexity.SATBankCursor
