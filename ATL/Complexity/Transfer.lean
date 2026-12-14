import ATL.Complexity.Decrement

/-! Move the source value into a distinct destination by counted addition. -/
namespace ATL.Complexity.Transfer
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop

/-- Only a successful zero test ends the loop. A destination carry must
not stop it early, so both increment exits request another iteration. -/
def addOne (distance : Nat) : Routine :=
  Control.branch (call true distance) (fun _ => pureFlag false)

def action (src dst : Nat) (zero : Bool) : Routine :=
  if zero then pureFlag true
  else Control.branch (Decrement.dec src) (fun _ => addOne dst)

def step (src dst : Nat) := Control.branch (call false src) (action src dst)

def program (src dst : Nat) := untilTrue (step src dst)

structure Slots (r a j h : Nat) : Prop where
  distinct : a ≠ j
  source : a < h
  target : j < h
  home : h < r

def low (c a j : Nat) (w : List Bool) := min (offset c a w) (offset c j w)

/-- Positions outside the digits include both the marker and the delimiter. -/
def Outside (p k x : Nat) := x ≤ p ∨ p+k < x

def Unchanged (c a j : Nat) (w : List Bool) (t u : Tape) : Prop :=
  ∀ x, Outside (offset c a w) (widthAt c w) x →
    Outside (offset c j w) (widthAt c w) x → u x = t x

private theorem delimiter (bs : List Bool) (p : Nat) (t : Tape) :
    body p bs t (p+bs.length) = .blank := by
  induction bs generalizing p t with
  | nil => simp [body,put]
  | cons b bs ih =>
    rw [body,List.length_cons,show p+(bs.length+1) = p+1+bs.length by omega,ih]

variable {c r a j h : Nat} {w : List Bool} {t u : Tape} {xs ys : List Bool}

theorem outside_write {p x : Nat} (old : Stores t p xs) (len : ys.length = xs.length)
    (away : Outside p xs.length x) : layout p ys t x = t x := by
  unfold Outside at away
  by_cases e : x = p
  · subst x
    rw [old.marker,layout,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    simp [put]
  by_cases d : x = p+xs.length+1
  · have endCell (bs : List Bool) (sz : bs.length = xs.length) :
        layout p bs t x = .blank := by
      rw [layout,show x = p+1+bs.length by omega,delimiter]
    exact (endCell ys len).trans ((endCell xs rfl).symm.trans (congrFun old x))
  exact frame _ _ _ _ (by omega)

def moved (c a j : Nat) (w : List Bool) (xs ys : List Bool) (t : Tape) :=
  updated true c j w ys (Decrement.changeAt c a w xs t)

structure Data (c r a j : Nat) (w : List Bool) (t : Tape) (xs ys : List Bool) : Prop where
  valid : Valid c r w t
  sourceWidth : xs.length = widthAt c w
  targetWidth : ys.length = widthAt c w
  source : Stores t (offset c a w) xs
  target : Stores t (offset c j w) ys

theorem Data.advance (s : Data c r a j w t xs ys) (slots : Slots r a j h) :
    Data c r a j w (moved c a j w xs ys t) (Decrement.predBits xs) (digits true ys) := by
  have v := Decrement.valid_after s.valid (Nat.lt_trans slots.source slots.home) s.sourceWidth
  have len := (Decrement.length_pred xs).trans s.sourceWidth
  exact ⟨valid_update true v (Nat.lt_trans slots.target slots.home) s.targetWidth,
    len,(width true ys).trans s.targetWidth,
    other_slot true s.targetWidth slots.distinct len Decrement.target,
    stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)⟩

theorem Data.frame (s : Data c r a j w t xs ys) (ne : a ≠ j) :
    Unchanged c a j w t (moved c a j w xs ys t) := by
  intro x src dst
  have target := Decrement.other (Ne.symm ne) s.sourceWidth s.targetWidth s.target
  rw [← s.sourceWidth] at src
  rw [← s.targetWidth] at dst
  exact (outside_write target (width true ys) dst).trans
    (outside_write s.source (Decrement.length_pred xs) src)


variable (i : Position w)

private theorem home_bound (slots : Slots r a j h) :
    low c a j w ≤ offset c h w := by
  apply Nat.le_trans (Nat.min_le_left _ _)
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt slots.source)) _

theorem test_source (slots : Slots r a j h) (s : Data c r a j w t xs ys) :
    Exec i (low c a j w) (offset c h w) (call false (h-a)) t t (flag false xs) := by
  have z := slot_call (i := i) false s.valid slots.source slots.home s.sourceWidth
    s.source (Nat.min_le_left _ (offset c j w))
  unfold updated at z
  have e : layout (offset c a w) xs t = t := s.source
  rw [test_digits,e] at z
  exact z

theorem stop_zero (slots : Slots r a j h) (s : Data c r a j w t xs ys)
    (zero : value xs = 0) :
    Exec i (low c a j w) (offset c h w) (step (h-a) (h-j)) t t true := by
  have test := test_source i slots s
  rw [(zero_iff xs).mpr zero] at test
  exact Exec.branching (action (h-a) (h-j)) test (pure_exec true (home_bound slots))

theorem move_positive (slots : Slots r a j h) (s : Data c r a j w t xs ys)
    (pos : 0 < value xs) :
    Exec i (low c a j w) (offset c h w) (step (h-a) (h-j)) t
      (moved c a j w xs ys t) false := by
  have test := test_source i slots s
  have nonzero : flag false xs = false := by
    cases e : flag false xs with
    | false => rfl
    | true => have := (zero_iff xs).mp e; omega
  rw [nonzero] at test
  have dec := Decrement.remote_exec i (h-a-1) s.valid
    (show a+(h-a-1+1) < r by have := slots.source; have := slots.home; omega)
    s.sourceWidth s.source
  have left := slots.source
  rw [show h-a-1+1 = h-a by omega,show a+(h-a) = h by omega,
    (Decrement.positive xs pos).1] at dec
  have d : Exec i (low c a j w) (offset c h w) (Decrement.dec (h-a)) t
      (Decrement.changeAt c a w xs t) false :=
    Silent.widen dec (Nat.min_le_left _ _) (Nat.le_refl _)
  have v := Decrement.valid_after s.valid (Nat.lt_trans left slots.home) s.sourceWidth
  have target := Decrement.other (Ne.symm slots.distinct) s.sourceWidth s.targetWidth s.target
  have inc := slot_call (i := i) true v slots.target slots.home s.targetWidth target
    (Nat.min_le_right (offset c a w) _)
  have add := Exec.branching (fun _ => pureFlag false) inc (pure_exec false (home_bound slots))
  exact Exec.branching (action (h-a) (h-j)) test
    (Exec.branching (fun _ => addOne (h-j)) d add)

/-- A positive source prevents borrow. If the total fits, the target
cannot overflow and the new pair has the same sum. -/
theorem one_step (pos : 0 < value xs) (fit : value xs + value ys < 2^ys.length) :
    Decrement.borrow xs = false ∧ flag true ys = false ∧
    value (Decrement.predBits xs) + value (digits true ys) = value xs + value ys := by
  obtain ⟨borrow,sub⟩ := Decrement.positive xs pos
  have noCarry : flag true ys = false := by
    cases e : flag true ys with
    | false => rfl
    | true => have := (overflow_iff ys).mp e; omega
  exact ⟨borrow,noCarry,by rw [sub,succ_of_no_overflow ys noCarry]; omega⟩


/-- The source is the decreasing rank. The proof counts destination
wraps to account for every unit even when the sum exceeds capacity. -/
def Inv (c r a j : Nat) (w : List Bool) (t : Tape) (x y rank elapsed : Nat)
    (u : Tape) : Prop :=
  ∃ bs ds wraps, Data c r a j w u bs ds ∧ Unchanged c a j w t u ∧
    value bs = rank ∧ rank + elapsed = x ∧
    value ds + wraps * 2^widthAt c w = y + elapsed

theorem inv_safe {x y rank elapsed : Nat} (inv : Inv c r a j w t x y rank elapsed u)
    (fit : x+y < 2^widthAt c w) (pos : 0 < rank) :
    ∃ bs ds, Data c r a j w u bs ds ∧ value bs + value ds = x+y ∧
      Decrement.borrow bs = false ∧ flag true ds = false := by
  obtain ⟨bs,ds,wraps,s,_,src,initial,total⟩ := inv
  have none : wraps = 0 := by
    by_cases h : wraps = 0
    · exact h
    have le := Nat.mul_le_mul_right (2^widthAt c w) (show 1 ≤ wraps by omega)
    rw [Nat.one_mul] at le
    omega
  rw [none,Nat.zero_mul] at total
  have good := one_step (show 0 < value bs by omega)
    (show value bs + value ds < 2^ds.length by rw [s.targetWidth]; omega)
  exact ⟨bs,ds,s,by omega,good.1,good.2.1⟩

def Post (c r a j : Nat) (w : List Bool) (t : Tape) (x y count : Nat) (u : Tape) : Prop :=
  count = x+1 ∧ Unchanged c a j w t u ∧
    ∃ ds, Data c r a j w u (List.replicate (widthAt c w) false) ds ∧
      value ds = (x+y) % 2^widthAt c w

theorem progress (slots : Slots r a j h) {x y rank elapsed : Nat}
    (inv : Inv c r a j w t x y rank elapsed u) :
    ∃ v b, Exec i (low c a j w) (offset c h w) (step (h-a) (h-j)) u v b ∧
      (if b then Post c r a j w t x y (elapsed+1) v
       else ∃ m < rank, Inv c r a j w t x y m (elapsed+1) v) := by
  obtain ⟨bs,ds,wraps,s,frame,src,initial,total⟩ := inv
  by_cases zero : value bs = 0
  · refine ⟨u,true,stop_zero i slots s zero,?_⟩
    have allZero := zero_digits bs zero
    rw [s.sourceWidth] at allZero
    have small := fits ds
    rw [s.targetWidth] at small
    have sum : x+y = value ds + wraps * 2^widthAt c w := by omega
    refine ⟨by omega,frame,ds,by rw [← allZero]; exact s,?_⟩
    rw [sum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  · have pos : 0 < value bs := by omega
    have sub := (Decrement.positive bs pos).2
    have inc := increment ds
    rw [s.targetWidth] at inc
    refine ⟨_,false,move_positive i slots s pos,rank-1,by omega,
      _,_,wraps+(flag true ds).toNat,s.advance slots,?_,by omega,by omega,?_⟩
    · intro z za zj
      exact (s.frame slots.distinct z za zj).trans (frame z za zj)
    · rw [Nat.add_mul]
      omega

theorem counted (slots : Slots r a j h) (s : Data c r a j w t xs ys) :
    ∃ u, Trace i (low c a j w) (offset c h w) (step (h-a) (h-j)) t (value xs+1) u ∧
      Post c r a j w t (value xs) (value ys) (value xs+1) u := by
  have init : Inv c r a j w t (value xs) (value ys) (value xs) 0 t :=
    ⟨xs,ys,0,s,fun _ _ _ => rfl,rfl,rfl,by simp⟩
  obtain ⟨k,u,trace,_,_,post⟩ := ranked (Inv c r a j w t (value xs) (value ys))
    (Post c r a j w t (value xs) (value ys)) (fun _ _ _ => progress i slots) init
  rw [Nat.zero_add] at post
  have eq := post.1
  rw [eq] at trace post
  exact ⟨u,trace,post⟩


theorem modular (slots : Slots r a j h) (s : Data c r a j w t xs ys) :
    ∃ u ds, Exec i (low c a j w) (offset c h w) (program (h-a) (h-j)) t u true ∧
      Data c r a j w u (List.replicate (widthAt c w) false) ds ∧
      value ds = (value xs + value ys) % 2^widthAt c w ∧ Unchanged c a j w t u := by
  obtain ⟨u,trace,_,frame,ds,data,total⟩ := counted i slots s
  exact ⟨u,ds,trace.execution,data,total,frame⟩

theorem exact_sum (slots : Slots r a j h) (s : Data c r a j w t xs ys)
    (fit : value xs + value ys < 2^widthAt c w) :
    ∃ u ds, Exec i (low c a j w) (offset c h w) (program (h-a) (h-j)) t u true ∧
      Data c r a j w u (List.replicate (widthAt c w) false) ds ∧
      value ds = value xs + value ys ∧ Unchanged c a j w t u := by
  obtain ⟨u,ds,exec,data,total,frame⟩ := modular i slots s
  rw [Nat.mod_eq_of_lt fit] at total
  exact ⟨u,ds,exec,data,total,frame⟩

/-- Extending a computation at its first halt preserves its output and
accumulated space exactly. Both counters must lie left of the home marker. -/
theorem chain_sum (slots : Slots r a j h) (s : Data c r a j w t xs ys)
    (fit : value xs + value ys < 2^widthAt c w)
    {n : Nat} {M : Transducer n 1} {k : Nat} (first : M.FirstHalt w k)
    (input : (M.run w k).input = i) (head : (M.run w k).head = offset c h w)
    (tape : (M.run w k).tape = t) :
    let R := program (h-a) (h-j)
    let N := M.chain R.runOn
    ∃ v u ds, N.FirstHalt w v ∧
      N.run w v = cell i (rightLabel n (R.exit true)) (offset c h w) u ∧
      Data c r a j w u (List.replicate (widthAt c w) false) ds ∧
      value ds = value xs + value ys ∧ Unchanged c a j w t u ∧
      N.output w v = M.output w k ∧ N.space w v = M.space w k := by
  obtain ⟨u,ds,exec,data,total,frame⟩ := exact_sum i slots s fit
  obtain ⟨v,hv,eq,out,space⟩ := exec.chain_run first input head tape
  exact ⟨v,u,ds,hv,eq,data,total,frame,out,space⟩


theorem Unchanged.other {k : Nat} {zs : List Bool} (frame : Unchanged c a j w t u)
    (ka : k ≠ a) (kj : k ≠ j) (len : zs.length = widthAt c w)
    (stored : Stores t (offset c k w) zs) : Stores u (offset c k w) zs := by
  apply stores_of_agreement _ _ _ t
  intro x lo hi
  have mono (i l : Nat) (lt : i < l) : offset c i w + widthAt c w + 2 ≤ offset c l w := by
    rw [← stride]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  have away (l : Nat) (ne : k ≠ l) : Outside (offset c l w) (widthAt c w) x := by
    unfold Outside
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · have := mono k l lt
      omega
    · have := mono l k gt
      omega
  exact (frame x (away _ ka) (away _ kj)).trans (congrFun stored x).symm

theorem zeros (k : Nat) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,value,ih]

/-- A nonempty transfer from blank tape. Allocate three slots, increment
slot zero, and transfer its unit into slot one from the last marker. -/
theorem allocated_unit (c : Nat) (positive : 0 < c) (w : List Bool) :
    let M := (build c 2).chain (call true 2).runOn
    let N := M.chain (program 2 1).runOn
    ∃ v ds, N.FirstHalt w v ∧ (N.run w v).head = offset c 2 w ∧
      Data c 3 0 1 w (N.run w v).tape (List.replicate (widthAt c w) false) ds ∧
      value ds = 1 ∧ N.output w v = [] ∧ N.space w v ≤ offset c 3 w := by
  intro M N
  let z := List.replicate (widthAt c w) false
  let t := updated true c 0 w z (bank c w 3)
  have size : z.length = widthAt c w := List.length_replicate
  have fitsOne : 1 < 2^widthAt c w := by
    have pos : 0 < widthAt c w := Nat.mul_pos positive (Nat.succ_pos _)
    exact Nat.lt_of_le_of_lt pos Nat.lt_two_pow_self
  have zero : value z = 0 := zeros _
  have one : value (digits true z) = 1 := by
    have f : flag true z = false := by
      cases e : flag true z with
      | false => rfl
      | true => have := (overflow_iff z).mp e; rw [size] at this; omega
    rw [succ_of_no_overflow z f,zero]
  have data : Data c 3 0 1 w t (digits true z) z :=
    ⟨valid_update true (bank_valid c 3 w) (by decide : 0 < 3) size,
      (width true z).trans size,size,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl),
      other_slot true size (by decide : 1 ≠ 0) size (bank_slot c 3 w 1 (by decide))⟩
  obtain ⟨k,first,e,out,bound⟩ := allocated_call true c 0 1 w
  have slots : Slots 3 0 1 2 := ⟨by decide,by decide,by decide,by decide⟩
  obtain ⟨v,u,ds,halt,last,final,total,_,o,b⟩ :=
    chain_sum (LengthRegister.cursor w w.length (Nat.le_refl _)) slots data
      (by omega) first (by rw [e]; rfl) (by rw [e]; rfl) (by rw [e]; rfl)
  refine ⟨v,ds,halt,?_,?_,by omega,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩
  · unfold N M
    rw [last]
    rfl
  · unfold N M
    rw [last]
    exact final

end ATL.Complexity.Transfer
