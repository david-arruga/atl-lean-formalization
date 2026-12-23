import ATL.Encoding.ArrivalCommonStrideReady

/-! Supply the actual menu sizes on either side of the selected
coordinate. The gap fits because it is bounded by the first address
of the final action, regardless of which action was requested. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Blocks
variable {k : Nat}

def radices : {k : Nat} → Menus k → List Nat
  | 0,_ => []
  | _+1,d => (d 0).val :: radices (tailMenus d)

theorem product (d : Menus k) : (radices d).prod = entries d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [radices,List.prod_cons,ih,entries,Nat.mul_comm]

theorem split (d : Menus k) (a : Fin k) :
    ((radices d).take a.val).prod = before d a ∧
    ((radices d).drop (a.val+1)).prod = after d a := by
  induction k with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    cases a using Fin.cases with
    | zero => exact ⟨rfl,product (tailMenus d)⟩
    | succ b =>
      obtain ⟨l,r⟩ := ih (tailMenus d) b
      simp only [radices,Fin.val_succ,List.take_succ_cons,List.drop_succ_cons,List.prod_cons,
        l,r,before,after,Fin.cases_succ,and_self]

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

def args : Args :=
  let d := (x.rows s).menus
  ⟨(radices d).take a.val,(radices d).drop (a.val+1),i.val,(d a).val-1,
    Direct.base x s,x.game.copies.length⟩

theorem target_eq : target (args x s a i) = Stride.plan x s a i := by
  obtain ⟨l,r⟩ := split (x.rows s).menus a
  simp only [target,args,Args.n,Args.w,Args.x,Args.y,l,r,Stride.plan]
  rw [Nat.add_comm]

theorem origin :
    Direct.base x s + i.val * after (x.rows s).menus a < x.game.copies.length := by
  obtain ⟨l,r⟩ := Stride.products (x.rows s).menus a
  apply bounded x s a i
  unfold destinations indices runs
  apply List.mem_flatMap.mpr
  refine ⟨0,List.mem_range.mpr l,?_⟩
  simp [List.mem_range'_1,r]

theorem fits :
    let p := args x s a i
    p.x < p.domain ∧ p.y < p.domain := by
  let d := (x.rows s).menus
  have pos := (d a).property
  let j : Act x s a := ⟨(d a).val-1,show (d a).val-1 < (d a).val by omega⟩
  have h := (split (x.rows s).menus a).2
  simp only [args,Args.x,Args.y,Args.w,h]
  rw [Nat.add_comm]
  exact ⟨origin x s a i,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (origin x s a j)⟩

theorem cell_halt :
    let p := args x s a i
    let v := (Field.dest x.game.copies.length).list.bits (Forward.proposal x s a i)
    Local.after prog (2*steps p) (Local.install p.start) =
      Local.install (send ((Stride.plan x s a i).result v)) ∧
    ∀ t, Local.stopped prog (Local.after prog t (Local.install p.start)).phase =
      true ↔ 2*steps p ≤ t := by
  obtain ⟨hx,hy⟩ := fits x s a i
  have h := physical (args x s a i) hx hy
  rw [target_eq,Stride.plan_eq,cell_eq] at h
  exact h

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
