import ATL.Encoding.RelationNestTest

/-! A uniform bound from state counts and the two menu dimensions.
This clock includes loop tests, log traffic, neutral elements and all
delayed postfix operators, even when a group is empty. -/
namespace ATL.Encoding.Listed.Relation.VM.Nest
open Gather (values block)

def rowSize (N : Nat) := N*(N+2)
def menuSize (N : Nat) := N*(rowSize N+2)
def readCost (N : Nat) := (4*N+6)*N+4*N+6
def uCost (N : Nat) := N*(readCost N+2*N+4)+1+(6*N+4+(2*rowSize N+1))
def vCost (N : Nat) := N*(uCost N+2*N+4)+1+(6*N+4)
def yCost (N : Nat) := N*(vCost N+3)+1+(6*N+4+(2*menuSize N+1))
def budget (N : Nat) := N*(yCost N+2*rowSize N+4)+1+(6*N+4+(2*menuSize N+1))

variable {q r w N : Nat} {xs : List (List (Fin q))} {ys : List (List (Fin r))}
  {a : List (Fin q)} {b : List (Fin r)}

theorem each_le {α : Type} (f : α → Nat) (l : List α) (m : Nat) (hlen : l.length ≤ N)
    (h : ∀ i ∈ l, f i ≤ m) : eachTime f l ≤ N*m+1 := by
  have g : (l.map f).sum ≤ l.length*m := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
      exact Nat.add_le_add (h i (by simp))
        (ih (by simp at hlen; omega) (fun j t => h j (by simp [t])))
  exact Nat.add_le_add_right (Nat.le_trans g (Nat.mul_le_mul_right _ hlen)) 1

theorem sizeRow (hq : q ≤ N) (ha : a.length ≤ N) :
    (values (a.map Fin.val)).length ≤ rowSize N := by
  have g := Rows.values_le a
  rw [rowSize,Nat.mul_comm]
  exact Nat.le_trans g (Nat.mul_le_mul (by omega) ha)

theorem sizeMenu (hq : q ≤ N) (hx : Fits xs N) : (body (erase xs)).length ≤ menuSize N := by
  have g : (body (erase xs)).length ≤ xs.length * (rowSize N+2) := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      have s := sizeRow hq (hx.2 a (by simp))
      have t := ih ⟨by have := hx.1; simp at this; omega,fun x e => hx.2 x (by simp [e])⟩
      change (block (a.map Fin.val) ++ body (erase xs)).length ≤ _
      rw [List.length_append,block,List.length_cons,List.length_append,List.length_cons,
        List.length_nil,List.length_cons,Nat.succ_mul]
      omega
  exact Nat.le_trans g (Nat.mul_le_mul_right _ hx.1)

theorem read_le (rev : Bool) (hw : w ≤ N) {i j : Nat} (hi : i ≤ N) (hj : j ≤ N) :
    Framed.ticks rev w i j ≤ readCost N := by
  have u := Nat.mul_le_mul (show 4*w+6 ≤ 4*N+6 by omega) hi
  have v := Nat.mul_le_mul (show 4*w+6 ≤ 4*N+6 by omega) hj
  cases rev <;> simp only [Framed.ticks,Framed.time,Framed.pair,readCost,if_true,
    Bool.false_eq_true,if_false] <;> omega

variable (rev : Bool)

theorem u_le (hw : w ≤ N) (hq : q ≤ N) (ha : a.length ≤ N) {j : Nat} (hj : j ≤ N) :
    uTime rev w (a.map Fin.val) j ≤ uCost N := by
  have s := sizeRow hq ha
  rw [uTime,uCost,List.length_map]
  apply Nat.add_le_add _ (by omega)
  apply each_le _ _ _ (by simpa)
  intro i hi
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  have e := read_le rev hw (Nat.le_trans (Nat.le_of_lt i.isLt) hq) hj
  unfold uStep
  omega

theorem v_le (hw : w ≤ N) (hq : q ≤ N) (hr : r ≤ N)
    (ha : a.length ≤ N) (hb : b.length ≤ N) :
    vTime rev w (a.map Fin.val) (b.map Fin.val) ≤ vCost N := by
  rw [vTime,vCost,List.length_map]
  apply Nat.add_le_add _ (by omega)
  apply each_le _ _ _ (by simpa)
  intro j hj
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
  have e := u_le rev hw hq ha (Nat.le_trans (Nat.le_of_lt j.isLt) hr)
  unfold vStep
  omega

theorem y_le (hw : w ≤ N) (hq : q ≤ N) (hr : r ≤ N)
    (ha : a.length ≤ N) (hy : Fits ys N) :
    yTime rev w (erase ys) (a.map Fin.val) ≤ yCost N := by
  have s := sizeMenu hr hy
  have h : (erase ys).length ≤ N := by simpa [erase] using hy.1
  rw [yTime,yCost]
  apply Nat.add_le_add _ (by omega)
  apply each_le _ _ _ h
  intro b hb
  obtain ⟨b,eb,rfl⟩ := List.mem_map.mp hb
  have e := v_le rev hw hq hr ha (hy.2 _ eb)
  unfold yStep
  omega

theorem bound (hw : w ≤ N) (hq : q ≤ N) (hr : r ≤ N) (hx : Fits xs N) (hy : Fits ys N) :
    time rev w (erase xs) (erase ys) ≤ budget N := by
  have s := sizeMenu hq hx
  have h : (erase xs).length ≤ N := by simpa [erase] using hx.1
  rw [time,budget]
  apply Nat.add_le_add _ (by omega)
  apply each_le _ _ _ h
  intro a ha
  obtain ⟨a,ea,rfl⟩ := List.mem_map.mp ha
  have g := sizeRow hq (hx.2 _ ea)
  have e := y_le rev hw hq hr (hx.2 _ ea) hy
  unfold xStep advanceTime
  omega

end ATL.Encoding.Listed.Relation.VM.Nest
