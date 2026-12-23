import ATL.Encoding.ArrivalCommonStridePrice

/-! Explicit bounds using row degree, address width and player count.
The cost of supplying the unary row base remains visible. -/
namespace ATL.Encoding.Listed.Forward.Common.Restricted.Setup
open Blocks

theorem work_bound (p : Args) (D : Nat) (hn : 0 < p.n) (hw : 0 < p.w)
    (a : p.n ≤ D) (b : p.w ≤ D) (c : p.index*p.w ≤ D) (d : p.other*p.w ≤ D) :
    p.work ≤ (p.pre.length + 3*p.post.length + 2)*(7*D+4) + p.base + 16 := by
  have l := product_bound p.pre 1 D hn a (by rw [Nat.mul_one]; exact a)
  have r := product_bound p.post 1 D hw b (by rw [Nat.mul_one]; exact b)
  have x := digit_bound p.post p.index D hw b c
  have y := digit_bound p.post p.other D hw b d
  rw [Nat.succ_mul p.post.length] at x y
  rw [Args.work,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3]
  unfold Product.time
  omega

theorem exact_setup (p : Args) (hx : p.x < p.domain) (hy : p.y < p.domain) :
    prepare p = p.work + (p.x+p.y)*(2*indexWidth p.domain+5) + 7 := by
  rw [prepare,address_time _ _ hx,address_time _ _ hy,Nat.add_mul]
  rw [show 2*indexWidth p.domain+5 = (2*indexWidth p.domain+4)+1 by rfl,
    Nat.mul_succ p.x (2*indexWidth p.domain+4),Nat.mul_succ p.y (2*indexWidth p.domain+4)]
  omega

theorem arity {k : Nat} (d : Menus k) : (radices d).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [radices,List.length_cons,ih]

theorem factors {k : Nat} (d : Menus k) (a : Fin k) :
    before d a ≤ entries d ∧ after d a ≤ entries d ∧ (d a).val * after d a ≤ entries d := by
  obtain ⟨l,r⟩ := Stride.products d a
  have pos := (d a).property
  rw [Blocks.factor d a]
  have e := Nat.le_mul_of_pos_left ((d a).val * after d a) l
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos pos r),
    Nat.le_trans (Nat.le_mul_of_pos_left _ pos) e,e⟩

variable (x : GameInput) (s : State x) (a : Player x) (i : Act x s a)

theorem row_work :
    (args x s a i).work ≤ (3*x.players.val)*(7*degree x s+4) + Direct.base x s + 16 := by
  let d := (x.rows s).menus
  obtain ⟨l,r⟩ := split d a
  obtain ⟨hn,hw⟩ := Stride.products d a
  obtain ⟨u,v,t⟩ := factors d a
  have hi : i.val < (d a).val := i.isLt
  have b : (args x s a i).work ≤
      (((radices d).take a.val).length + 3*((radices d).drop (a.val+1)).length + 2) *
        (7*entries d+4) + Direct.base x s + 16 := by
    change (args x s a i).n = before d a at l
    change (args x s a i).w = after d a at r
    apply work_bound
    · exact l.symm ▸ hn
    · exact r.symm ▸ hw
    · exact l.symm ▸ u
    · exact r.symm ▸ v
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hi)) (by rw [r]; exact t)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by rw [r]; exact t)
  apply Nat.le_trans b
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  rw [List.length_take,List.length_drop,arity]
  omega

theorem physical_bound :
    let p := args x s a i
    let b := indexWidth x.game.copies.length
    2*steps p ≤ 2*((3*x.players.val)*(7*degree x s+4) + Direct.base x s +
      (p.x+p.y)*(2*b+5) + 23) + 20*(work x s a i * (1+b)) := by
  intro p b
  obtain ⟨hx,hy⟩ := fits x s a i
  have g := (Stride.budget x s a i).2
  rw [← target_eq] at g
  have l := row_work x s a i
  change p.work ≤ _ at l
  change 2*Stride.time p.n p.w b ≤ _ at g
  rw [steps,exact_setup p hx hy,Nat.mul_add]
  rw [show indexWidth p.domain = b from rfl]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) g

end ATL.Encoding.Listed.Forward.Common.Restricted.Setup
