import ATL.Complexity.SATChildView

/-! Reverse a completed child scan, keeping the old bit in each cell.
A changed bit reports a successful child. -/
namespace ATL.Complexity.SATChildRestore
open Encoding SATCanvas SATTypeBits SATSnapshot SATBankTape SATTableCounter
open DecisionLink TickPath

variable (v d : Word)

theorem shrink (k : Nat) (lt : k < d.length) (len : d.length = v.length) :
    put (bank v (d.take (k+1))) (cell k) (.input (v[k]'(by omega))) =
      bank v (d.take k) := by
  funext i
  unfold put
  split
  · subst i
    rw [atCell,digit,List.getElem?_eq_getElem (by omega : k < v.length),
      List.getElem?_eq_none (by simp; omega : (d.take k).length ≤ k)]
  · rename_i ne
    simp only [bank,digit,List.getElem?_take]
    unfold cell at ne
    split
    · have eq : ((-4-i).toNat < k+1) = ((-4-i).toNat < k) := propext (by omega)
      simp only [eq]
    · rfl

def state (b : Bool) : Fin 6 := if b then 3 else 2
def halt (b : Bool) : Fin 6 := if b then 5 else 4

def machine : Machine 6 space where
  start := 0
  answer q := if q.val < 4 then none else some (q == 5)
  transition q z :=
    let d := digitAt z
    if q == 0 then ⟨1,z,.left⟩
    else if q == 1 then
      if marked d then ⟨1,z,.left⟩ else ⟨2,z,.right⟩
    else if marked d then
      ⟨state (q == 3 || old d != fresh d),replace z (.input (old d)),.right⟩
    else ⟨halt (q == 3),z,.stay⟩

variable (x : FormulaInput) (w v d : Word)
local notation "s" => atRow x w v d

theorem outward (len : d.length = v.length) (j : Nat) (lt : j ≤ d.length) :
    Path machine ⟨1,cell 0,s⟩ j ⟨1,cell j,s⟩ := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    have a : Path machine ⟨1,cell j,s⟩ 1 ⟨1,cell j+(-1),s⟩ :=
      InputCursor.unchanged (m := .left) rfl rfl
        (by simp [machine,prior x w v d j (Nat.le_of_eq len) lt])
    rw [show cell (j+1) = cell j+(-1) by unfold cell; omega]
    exact join (ih (by omega)) a

theorem install (len : d.length = v.length) (k : Nat) (lt : k < d.length) (b : Bool) :
    let c := b || (v[k]'(by omega)) != d[k]
    Path machine ⟨state b,cell k,frame x w (bank v (d.take (k+1)))⟩ 1
      ⟨state c,cell k+1,frame x w (bank v (d.take k))⟩ := by
  rw [← shrink v d k lt len]
  apply edit x w (by unfold cell; omega) (by cases b <;> rfl)
  have e := SATBankTape.read x w (bank v (d.take (k+1))) (cell k) (by unfold cell; omega)
  have le : (d.take (k+1)).length ≤ v.length := by simp; omega
  have hk : k < (d.take (k+1)).length := by simp; omega
  rw [processed _ _ _ le hk,List.getElem_take] at e
  obtain ⟨u,y,z⟩ := unpack (v[k]'(by omega)) d[k]
  cases b <;> simp [machine,e,u,y,z,state]

theorem inward (len : d.length = v.length) (k : Nat) (le : k ≤ d.length) (b : Bool) :
    Path machine ⟨state b,cell k+1,frame x w (bank v (d.take k))⟩ k
      ⟨state (b || v.take k != d.take k),-3,tape x w v⟩ := by
  induction k generalizing b with
  | zero =>
    rw [List.take_zero,empty]
    simp only [List.take_zero,bne_self_eq_false,Bool.or_false]
    exact .refl _
  | succ k ih =>
    have lt : k < v.length := by omega
    let c := b || v[k] != d[k]
    have p := join (install x w v d len k le b) (ih (by omega) c)
    have diff : (c || v.take k != d.take k) = (b || v.take (k+1) != d.take (k+1)) := by
      rw [List.take_succ_eq_append_getElem lt,List.take_succ_eq_append_getElem le]
      have eq : v.take k ++ [v[k]] = d.take k ++ [d[k]] ↔
          v.take k = d.take k ∧ v[k] = d[k] := by
        constructor
        · intro h
          have a := List.append_inj h (by simp [len])
          exact ⟨a.1,(List.cons.inj a.2).1⟩
        · rintro ⟨a,h⟩; rw [a,h]
      apply Bool.eq_iff_iff.mpr
      simp only [c,Bool.or_eq_true,bne_iff_ne,ne_eq,eq]; grind
    rw [diff,Nat.add_comm 1 k] at p
    rw [show cell (k+1)+1 = cell k by unfold cell; omega]
    exact p

theorem call (len : d.length = v.length) :
    Call machine (-3) s (2*d.length+3) (v != d) (-3) (tape x w v) := by
  have start : Path machine ⟨0,-3,s⟩ 1 ⟨1,cell 0,s⟩ :=
    InputCursor.unchanged (m := .left) rfl rfl rfl
  have e : digitAt (s (cell d.length)) = .blank := by
    rw [atRow,SATBankTape.read _ _ _ _ (by unfold cell; omega),atCell,digit,
      List.getElem?_eq_none (by omega : v.length ≤ d.length)]
  have turn : Path machine ⟨1,cell d.length,s⟩ 1 ⟨2,cell d.length+1,s⟩ :=
    InputCursor.unchanged (m := .right) rfl rfl (by simp [machine,e,marked])
  have r := inward x w v d len d.length (Nat.le_refl _) false
  rw [List.take_length,List.take_of_length_le (by omega : v.length ≤ d.length),
    Bool.false_or] at r
  have blank := SATBankTape.head x w v []
  rw [atRow,empty] at blank
  have last : Path machine ⟨state (v != d),-3,tape x w v⟩ 1
      ⟨halt (v != d),-3,tape x w v⟩ := by
    unfold tape
    exact InputCursor.unchanged (m := .stay) (by cases (v != d) <;> rfl) rfl
      (by cases (v != d) <;> simp [machine,state,halt,blank,marked])
  have p := join (join start (outward x w v d len _ (Nat.le_refl _))) (join turn (join r last))
  rw [show 2*d.length+3 = 1+d.length+(1+(d.length+1)) by omega]
  exact ⟨_,p,by cases (v != d) <;> rfl⟩

end ATL.Complexity.SATChildRestore
