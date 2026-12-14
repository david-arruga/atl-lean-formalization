import ATL.Complexity.PreservingAdd

/-! Multiply and accumulate by a counted loop over source-preserving addition. -/
namespace ATL.Complexity.Multiply
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop

/-- Distances from the home marker are fixed in the finite control.
Only a positive multiplier enters the decrement and addition branch. -/
def action (x y z b : Nat) (zero : Bool) : Routine :=
  if zero then pureFlag true else
    Control.branch (Decrement.dec x) (fun borrow =>
      if borrow then pureFlag true else
        Control.branch (PreservingAdd.program y z b) (fun _ => pureFlag false))

def step (x y z b : Nat) := Control.branch (call false x) (action x y z b)

def program (x y z b : Nat) := untilTrue (step x y z b)

structure Positions (r x y z b h : Nat) extends PreservingAdd.Positions r y z b h where
  multiplierLeft : x < h
  xy : x ≠ y
  xz : x ≠ z
  xb : x ≠ b

def low (c x y z b : Nat) (w : List Bool) :=
  min (offset c x w) (PreservingAdd.leftEnd c y z b w)

def cleared (c : Nat) (w : List Bool) := List.replicate (widthAt c w) false

/-- At each outer loop boundary the temporary slot is zero. -/
structure State (c r x y z b : Nat) (w : List Bool) (t : Tape)
    (xs ys zs : List Bool) : Prop where
  add : PreservingAdd.Triple c r y z b w t ys zs (cleared c w)
  len : xs.length = widthAt c w
  counter : Stores t (offset c x w) xs

variable {c r x y z b h : Nat} {w : List Bool} {t u : Tape} {xs ys zs : List Bool}

theorem decrement_state (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs) :
    State c r x y z b w (Decrement.changeAt c x w xs t) (Decrement.predBits xs) ys zs := by
  have v := Decrement.valid_after s.add.valid (Nat.lt_trans p.multiplierLeft p.home) s.len
  exact ⟨⟨⟨v,s.add.sourceWidth,s.add.targetWidth,
      Decrement.other p.xy.symm s.len s.add.sourceWidth s.add.source,
      Decrement.other p.xz.symm s.len s.add.targetWidth s.add.target⟩,
      s.add.tmpWidth,Decrement.other p.xb.symm s.len s.add.tmpWidth s.add.tmp⟩,
    (Decrement.length_pred xs).trans s.len,Decrement.target⟩

variable (i : Position w)

private theorem limit (p : Positions r x y z b h) : low c x y z b w ≤ offset c h w :=
  Nat.le_trans (Nat.min_le_left _ _) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_of_lt p.multiplierLeft)) _)

theorem test (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs) :
    Exec i (low c x y z b w) (offset c h w) (call false (h-x)) t t (flag false xs) := by
  have run := slot_call (i := i) false s.add.valid p.multiplierLeft p.home s.len s.counter
    (Nat.min_le_left _ (PreservingAdd.leftEnd c y z b w))
  have eq : layout (offset c x w) xs t = t := s.counter
  unfold updated at run
  rw [test_digits,eq] at run
  exact run

theorem stop_zero (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs)
    (zero : value xs = 0) :
    Exec i (low c x y z b w) (offset c h w)
      (step (h-x) (h-y) (h-z) (h-b)) t t true := by
  have run := test i p s
  rw [(zero_iff xs).mpr zero] at run
  exact Exec.branching (action (h-x) (h-y) (h-z) (h-b)) run (pure_exec true (limit p))

theorem positive_step (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs)
    (pos : 0 < value xs) :
    ∃ v ds, Exec i (low c x y z b w) (offset c h w)
      (step (h-x) (h-y) (h-z) (h-b)) t v false ∧
      State c r x y z b w v (Decrement.predBits xs) ys ds ∧
      value ds = (value ys + value zs) % 2^widthAt c w ∧
      Transfer.Unchanged c x z w t v := by
  have run := test i p s
  have nonzero : flag false xs = false := by
    cases e : flag false xs with
    | false => rfl
    | true => have := (zero_iff xs).mp e; omega
  rw [nonzero] at run
  have left := p.multiplierLeft
  have dec := Decrement.remote_exec i (h-x-1) s.add.valid
    (show x+(h-x-1+1) < r by have := p.home; omega) s.len s.counter
  rw [show h-x-1+1 = h-x by omega,show x+(h-x) = h by omega,
    (Decrement.positive xs pos).1] at dec
  have d : Exec i (low c x y z b w) (offset c h w) (Decrement.dec (h-x)) t
      (Decrement.changeAt c x w xs t) false :=
    Silent.widen dec (Nat.min_le_left _ _) (Nat.le_refl _)
  have mid := decrement_state p s
  obtain ⟨v,ds,add,data,total,frame⟩ := PreservingAdd.modular_sum i p.toPositions mid.add
  have a : Exec i (low c x y z b w) (offset c h w)
      (PreservingAdd.program (h-y) (h-z) (h-b)) (Decrement.changeAt c x w xs t) v true :=
    Silent.widen add (Nat.min_le_right _ _) (Nat.le_refl _)
  have next := Exec.branching (fun _ => pureFlag false) a (pure_exec false (limit p))
  refine ⟨v,ds,?_,⟨data,mid.len,frame.other p.xz p.xz mid.len mid.counter⟩,total,?_⟩
  · apply Exec.branching (action (h-x) (h-y) (h-z) (h-b)) run
    exact Exec.branching (fun borrow => if borrow then pureFlag true else
      Control.branch (PreservingAdd.program (h-y) (h-z) (h-b)) (fun _ => pureFlag false)) d next
  · intro l lx lz
    rw [← s.len] at lx
    exact (frame l lz lz).trans (Transfer.outside_write s.counter (Decrement.length_pred xs) lx)


/-- After e additions the remaining multiplier is X-e. The accumulator
contains the running sum modulo the register capacity. -/
def Inv (c r x y z b : Nat) (w : List Bool) (t : Tape) (X : Nat) (ys : List Bool)
    (Z rank e : Nat) (u : Tape) : Prop :=
  ∃ ms ds, State c r x y z b w u ms ys ds ∧ Transfer.Unchanged c x z w t u ∧
    value ms = rank ∧ rank + e = X ∧
    value ds = (Z + e * value ys) % 2^widthAt c w

def Post (c r x y z b : Nat) (w : List Bool) (t : Tape) (X : Nat) (ys : List Bool)
    (Z count : Nat) (u : Tape) : Prop :=
  count = X+1 ∧ Transfer.Unchanged c x z w t u ∧
    ∃ ds, State c r x y z b w u (cleared c w) ys ds ∧
      value ds = (Z + X * value ys) % 2^widthAt c w

theorem progress (p : Positions r x y z b h) {X Z rank elapsed : Nat}
    (inv : Inv c r x y z b w t X ys Z rank elapsed u) :
    ∃ v f, Exec i (low c x y z b w) (offset c h w)
      (step (h-x) (h-y) (h-z) (h-b)) u v f ∧
      (if f then Post c r x y z b w t X ys Z (elapsed+1) v
       else ∃ m < rank, Inv c r x y z b w t X ys Z m (elapsed+1) v) := by
  obtain ⟨ms,ds,s,frame,remaining,total,acc⟩ := inv
  by_cases zero : value ms = 0
  · have eq := zero_digits ms zero
    rw [s.len] at eq
    refine ⟨u,true,stop_zero i p s zero,by omega,frame,ds,?_,?_⟩
    · unfold cleared
      rw [← eq]
      exact s
    · rw [show X = elapsed by omega]
      exact acc
  · have pos : 0 < value ms := by omega
    obtain ⟨v,out,exec,data,sum,same⟩ := positive_step i p s pos
    have sub := (Decrement.positive ms pos).2
    refine ⟨v,false,exec,rank-1,by omega,_,out,data,?_,by omega,by omega,?_⟩
    · intro l lx lz
      exact (same l lx lz).trans (frame l lx lz)
    · rw [sum,acc,Nat.add_mod_mod,Nat.succ_mul]
      congr 1
      omega

/-- If the final sum fits, each required addition also fits. -/
theorem no_wrap {X Z rank elapsed : Nat}
    (inv : Inv c r x y z b w t X ys Z rank elapsed u)
    (fit : Z + X * value ys < 2^widthAt c w) (pos : 0 < rank) :
    ∃ ms ds, State c r x y z b w u ms ys ds ∧ value ms = rank ∧
      value ds = Z + elapsed * value ys ∧ value ys + value ds < 2^widthAt c w := by
  obtain ⟨ms,ds,s,_,remaining,total,acc⟩ := inv
  have le := Nat.mul_le_mul_right (value ys) (show elapsed+1 ≤ X by omega)
  rw [Nat.succ_mul] at le
  rw [Nat.mod_eq_of_lt (by omega)] at acc
  exact ⟨ms,ds,s,remaining,acc,by omega⟩

theorem counted (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs) :
    ∃ u, Trace i (low c x y z b w) (offset c h w)
      (step (h-x) (h-y) (h-z) (h-b)) t (value xs+1) u ∧
      Post c r x y z b w t (value xs) ys (value zs) (value xs+1) u := by
  have small := fits zs
  rw [s.add.targetWidth] at small
  have init : Inv c r x y z b w t (value xs) ys (value zs) (value xs) 0 t :=
    ⟨xs,zs,s,fun _ _ _ => rfl,rfl,rfl,by simp [Nat.mod_eq_of_lt small]⟩
  obtain ⟨k,u,trace,_,_,post⟩ := ranked (Inv c r x y z b w t (value xs) ys (value zs))
    (Post c r x y z b w t (value xs) ys (value zs)) (fun _ _ _ => progress i p) init
  rw [Nat.zero_add] at post
  have eq := post.1
  rw [eq] at trace post
  exact ⟨u,trace,post⟩


theorem modular (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs) :
    ∃ u ds, Exec i (low c x y z b w) (offset c h w)
      (program (h-x) (h-y) (h-z) (h-b)) t u true ∧
      State c r x y z b w u (cleared c w) ys ds ∧
      value ds = (value zs + value xs * value ys) % 2^widthAt c w ∧
      Transfer.Unchanged c x z w t u := by
  obtain ⟨u,trace,_,frame,ds,data,total⟩ := counted i p s
  exact ⟨u,ds,trace.execution,data,total,frame⟩

theorem exact_accumulate (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs)
    (fit : value zs + value xs * value ys < 2^widthAt c w) :
    ∃ u ds, Exec i (low c x y z b w) (offset c h w)
      (program (h-x) (h-y) (h-z) (h-b)) t u true ∧
      State c r x y z b w u (cleared c w) ys ds ∧
      value ds = value zs + value xs * value ys ∧ Transfer.Unchanged c x z w t u := by
  obtain ⟨u,ds,exec,data,total,frame⟩ := modular i p s
  rw [Nat.mod_eq_of_lt fit] at total
  exact ⟨u,ds,exec,data,total,frame⟩

theorem exact_product (p : Positions r x y z b h)
    (s : State c r x y z b w t xs ys (cleared c w))
    (fit : value xs * value ys < 2^widthAt c w) :
    ∃ u ds, Exec i (low c x y z b w) (offset c h w)
      (program (h-x) (h-y) (h-z) (h-b)) t u true ∧
      State c r x y z b w u (cleared c w) ys ds ∧
      value ds = value xs * value ys ∧ Transfer.Unchanged c x z w t u := by
  have zero : value (cleared c w) = 0 := Transfer.zeros _
  obtain ⟨u,ds,exec,data,total,frame⟩ :=
    exact_accumulate i p s (by rw [zero,Nat.zero_add]; exact fit)
  rw [zero,Nat.zero_add] at total
  exact ⟨u,ds,exec,data,total,frame⟩

/-- Linking the routine to any valid entry leaves accumulated space
and the entire output prefix unchanged, even for modular products. -/
theorem chain_accumulate (p : Positions r x y z b h) (s : State c r x y z b w t xs ys zs)
    {n : Nat} {M : Transducer n 1} {k : Nat} (first : M.FirstHalt w k)
    (input : (M.run w k).input = i) (head : (M.run w k).head = offset c h w)
    (tape : (M.run w k).tape = t) :
    let R := program (h-x) (h-y) (h-z) (h-b)
    let N := M.chain R.runOn
    ∃ v u ds, N.FirstHalt w v ∧
      N.run w v = cell i (rightLabel n (R.exit true)) (offset c h w) u ∧
      State c r x y z b w u (cleared c w) ys ds ∧
      value ds = (value zs + value xs * value ys) % 2^widthAt c w ∧
      Transfer.Unchanged c x z w t u ∧
      N.output w v = M.output w k ∧ N.space w v = M.space w k := by
  obtain ⟨u,ds,exec,data,total,frame⟩ := modular i p s
  obtain ⟨v,hv,eq,out,space⟩ := exec.chain_run first input head tape
  exact ⟨v,u,ds,hv,eq,data,total,frame,out,space⟩


/-- A nonzero run from blank tape. Allocate five slots, set both
operands to one, and compute their product from the last marker. -/
theorem allocated_unit (c : Nat) (positive : 0 < c) (w : List Bool) :
    let A := (build c 4).chain (call true 4).runOn
    let B := A.chain (call true 3).runOn
    let M := B.chain (program 4 3 2 1).runOn
    let one := digits true (cleared c w)
    ∃ v, M.FirstHalt w v ∧ (M.run w v).head = offset c 4 w ∧
      State c 5 0 1 2 3 w (M.run w v).tape (cleared c w) one one ∧
      value one = 1 ∧ M.output w v = [] ∧ M.space w v ≤ offset c 5 w := by
  intro A B M one
  let zero := cleared c w
  let t₁ := updated true c 0 w zero (bank c w 5)
  let t₂ := updated true c 1 w zero t₁
  let pos := LengthRegister.cursor w w.length (Nat.le_refl _)
  have size : zero.length = widthAt c w := List.length_replicate
  have oneLen : one.length = widthAt c w := (width true zero).trans size
  have small : 1 < 2^widthAt c w :=
    Nat.lt_of_le_of_lt (Nat.mul_pos positive (Nat.succ_pos _)) Nat.lt_two_pow_self
  have oneVal : value one = 1 := by
    have zv : value zero = 0 := Transfer.zeros _
    have f : flag true zero = false := by
      cases eq : flag true zero with
      | false => rfl
      | true =>
        have := (overflow_iff zero).mp eq
        rw [size] at this
        omega
    exact (succ_of_no_overflow zero f).trans (by rw [zv])
  have v₁ : Valid c 5 w t₁ := valid_update true (bank_valid c 5 w) (by decide : 0 < 5) size
  have v₂ : Valid c 5 w t₂ := valid_update true v₁ (by decide : 1 < 5) size
  have slot (j : Nat) (hj : j < 5) (ne : j ≠ 0) : Stores t₁ (offset c j w) zero :=
    other_slot true size ne size (bank_slot c 5 w j hj)
  have unchanged (j : Nat) (hj : j < 5) (ne : j ≠ 0) (ne' : j ≠ 1) :
      Stores t₂ (offset c j w) zero :=
    other_slot true size ne' size (slot j hj ne)
  have initial : State c 5 0 1 2 3 w t₂ one one zero :=
    ⟨⟨⟨v₂,oneLen,size,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl),
        unchanged 2 (by decide) (by decide) (by decide)⟩,
      size,unchanged 3 (by decide) (by decide) (by decide)⟩,
      oneLen,other_slot true size (by decide : 0 ≠ 1) oneLen
        (stores_of_agreement _ _ _ _ (fun _ _ _ => rfl))⟩
  have slots : Positions 5 0 1 2 3 4 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  obtain ⟨s,first,e,out,bound⟩ := allocated_call true c 0 3 w
  have inc : Exec pos (offset c 1 w) (offset c 4 w) (call true 3) t₁ t₂ (flag true zero) :=
    remote pos true 2 v₁ (by decide : 1+(2+1) < 5) size (slot 1 (by decide) (by decide))
  obtain ⟨u,hu,eu,ou,bu⟩ := inc.chain_run first (by rw [e]; rfl)
    (by rw [e]; rfl) (by rw [e]; rfl)
  obtain ⟨t,ds,exec,data,total,_⟩ := exact_product pos slots initial
    (by rw [oneVal,Nat.one_mul]; exact small)
  have eq := PreservingAdd.unique_bits (data.add.targetWidth.trans oneLen.symm)
    (total.trans (by rw [oneVal,Nat.one_mul]))
  subst ds
  obtain ⟨v,hv,ev,ov,bv⟩ := exec.chain_run hu (by rw [eu]; rfl)
    (by rw [eu]; rfl) (by rw [eu]; rfl)
  refine ⟨v,hv,?_,?_,oneVal,ov.trans (ou.trans out),Nat.le_trans (Nat.le_of_eq (bv.trans bu)) bound⟩
  · unfold M B A
    rw [ev]
    rfl
  · unfold M B A
    rw [ev]
    exact data

end ATL.Complexity.Multiply
