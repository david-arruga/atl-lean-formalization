import ATL.Complexity.RegisterLoop

/-! Fixed-width subtraction of one by conjugating the increment control.
Only work-cell reads and writes are recoded. The input alphabet is unchanged. -/
namespace ATL.Complexity.Decrement
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch

def invBits (xs : List Bool) := xs.map Bool.not
def predBits (xs : List Bool) := invBits (digits true (invBits xs))
def borrow (xs : List Bool) := flag true (invBits xs)

@[simp] theorem length_inv (xs : List Bool) : (invBits xs).length = xs.length := by
  simp [invBits]

@[simp] theorem length_pred (xs : List Bool) : (predBits xs).length = xs.length := by
  simp [predBits,width]

theorem complement (xs : List Bool) :
    value xs + value (invBits xs) + 1 = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change value (b::xs) + value ((!b)::invBits xs) + 1 = _
    cases b <;> simp [value,Nat.pow_succ] <;> omega

theorem borrow_iff (xs : List Bool) : borrow xs = true ↔ value xs = 0 := by
  rw [borrow,overflow_iff,length_inv]
  have := complement xs
  omega

theorem arithmetic (xs : List Bool) :
    value (predBits xs) + 1 = value xs + (borrow xs).toNat * 2^xs.length := by
  have a := complement xs
  have b := increment (invBits xs)
  have e := complement (digits true (invBits xs))
  rw [width,length_inv] at e
  rw [length_inv] at b
  unfold predBits borrow
  omega

theorem positive (xs : List Bool) (h : 0 < value xs) :
    borrow xs = false ∧ value (predBits xs) = value xs - 1 := by
  have b : borrow xs = false := by
    cases e : borrow xs with
    | false => rfl
    | true => have := (borrow_iff xs).mp e; omega
  have eq := arithmetic xs
  simp [b] at eq
  exact ⟨b,by omega⟩

theorem underflow (xs : List Bool) (h : value xs = 0) :
    borrow xs = true ∧ value (predBits xs) = 2^xs.length - 1 := by
  have b := (borrow_iff xs).mpr h
  have eq := arithmetic xs
  simp [b,h] at eq
  exact ⟨b,by omega⟩

def flip : Symbol 1 → Symbol 1
  | .input b => .input (!b)
  | s => s

@[simp] theorem flip_twice (s : Symbol 1) : flip (flip s) = s := by
  cases s <;> simp [flip]

def mirror (t : Tape) : Tape := fun j => flip (t j)

@[simp] theorem mirror_twice (t : Tape) : mirror (mirror t) = t := by
  funext j
  exact flip_twice _

private theorem mirror_put (t : Tape) (j : Nat) (s : Symbol 1) :
    mirror (put t j s) = put (mirror t) j (flip s) := by
  funext x
  by_cases e : x = j <;> simp [mirror,put,e]

private theorem mirror_body (p : Nat) (xs : List Bool) (t : Tape) :
    mirror (body p xs t) = body p (invBits xs) (mirror t) := by
  induction xs generalizing p t with
  | nil => exact mirror_put t p .blank
  | cons b xs ih =>
    rw [body,ih,mirror_put]
    rfl

theorem mirror_layout (p : Nat) (xs : List Bool) (t : Tape) :
    mirror (layout p xs t) = layout p (invBits xs) (mirror t) := by
  unfold layout
  rw [mirror_body,mirror_put]
  rfl

variable {w : List Bool} {n : Nat} {t : Tape} {p : Nat} {xs : List Bool}

theorem mirror_stores (h : Stores t p xs) : Stores (mirror t) p (invBits xs) := by
  unfold Stores at *
  rw [← mirror_layout,h]

theorem mirror_valid {c r : Nat} (h : Valid c r w t) : Valid c r w (mirror t) := by
  intro j hj
  obtain ⟨bs,len,e⟩ := h j hj
  exact ⟨invBits bs,by rw [length_inv,len],mirror_stores e⟩

def dual (M : Transducer n 1) : Transducer n 1 where
  start := M.start
  halt := M.halt
  transition q a s :=
    let action := M.transition q a (flip s)
    { action with write := flip action.write }

def reflect (x : Internal n 1 w) : Internal n 1 w := { x with tape := mirror x.tape }

theorem tick_dual (M : Transducer n 1) (x : Internal n 1 w) :
    (dual M).tick (reflect x) = (reflect (M.tick x).1,(M.tick x).2) := by
  simp only [tick,dual,reflect,mirror,flip_twice]
  split
  · rfl
  · dsimp
    congr 2
    funext j
    by_cases h : j = x.head <;> simp [mirror,h]


theorem silent_dual {M : Transducer n 1} {lo hi : Nat} {x y : Internal n 1 w}
    (h : Silent M lo hi x y) : Silent (dual M) lo hi (reflect x) (reflect y) := by
  induction h with
  | step a b c d e => exact .step a b c d (by rw [tick_dual,e])
  | trans _ _ left right => exact left.trans right

/-- The state count, entry and exits of the increment routine are reused. -/
def dec (d : Nat) : Routine :=
  { call true d with runOn := dual (call true d).runOn }

@[simp] theorem inv_twice (bs : List Bool) : invBits (invBits bs) = bs := by
  simp [invBits,List.map_map,Function.comp_def]

theorem local_segment (i : Position w) (p : Nat) (bs : List Bool) (t : Tape) :
    let R := dec 0
    Silent R.runOn p (p+bs.length+1)
      (cell i R.runOn.start p (layout p bs t))
      (cell i (R.exit (borrow bs)) p (layout p (predBits bs) t)) := by
  have h := silent_dual (segment i true p (invBits bs) (mirror t))
  rw [length_inv] at h
  simp only [reflect,cfg,mirror_twice,mirror_layout,inv_twice] at h
  exact h

variable {c r j : Nat}

def changeAt (c j : Nat) (w : List Bool) (xs : List Bool) (t : Tape) :=
  layout (offset c j w) (predBits xs) t

theorem remote_exec (i : Position w) (d : Nat) (valid : Valid c r w t)
    (index : j+(d+1) < r) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    Exec i (offset c j w) (offset c (j+(d+1)) w) (dec (d+1)) t
      (changeAt c j w xs t) (borrow xs) := by
  have h := silent_dual (remote i true d (mirror_valid valid) index
    ((length_inv xs).trans len) (mirror_stores stored))
  simp only [reflect,cell,updated,mirror_layout,mirror_twice] at h
  exact h

theorem target :
    Stores (changeAt c j w xs t) (offset c j w) (predBits xs) :=
  stores_of_agreement _ _ _ t (fun _ _ _ => rfl)

theorem valid_after (h : Valid c r w t) (hj : j < r) (len : xs.length = widthAt c w) :
    Valid c r w (changeAt c j w xs t) :=
  h.replace ⟨j,hj⟩ _ ((length_pred xs).trans len)

theorem other {a : Nat} {ys : List Bool} (ne : a ≠ j)
    (len : xs.length = widthAt c w) (size : ys.length = widthAt c w)
    (old : Stores t (offset c a w) ys) :
    Stores (changeAt c j w xs t) (offset c a w) ys := by
  have h := mirror_stores (other_slot true ((length_inv xs).trans len) ne
    ((length_inv ys).trans size) (mirror_stores old))
  simp only [updated,mirror_layout,inv_twice,mirror_twice] at h
  exact h

theorem pred_inc (bs : List Bool) : predBits (digits true bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change false :: invBits (invBits bs) = _
      rw [inv_twice]
    · change true :: predBits (digits true bs) = _
      rw [ih]

theorem inc_pred (bs : List Bool) : digits true (predBits bs) = bs := by
  have h := congrArg invBits (pred_inc (invBits bs))
  simp only [predBits,inv_twice] at h
  exact h

theorem borrow_after_inc (bs : List Bool) :
    borrow (digits true bs) = flag true bs := by
  have eq := arithmetic (digits true bs)
  rw [pred_inc,width] at eq
  have inc := increment bs
  have pos := Nat.pow_pos (show 0 < 2 by decide) (n := bs.length)
  cases e : borrow (digits true bs) <;> cases f : flag true bs <;>
    simp [e,f] at eq inc ⊢ <;> omega

/-- Compose two actual calls. Even a carry followed by a borrow
restores the original tape and returns the carry bit. -/
theorem round_trip (i : Position w) (d : Nat) (valid : Valid c r w t)
    (index : j+(d+1) < r) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    Exec i (offset c j w) (offset c (j+(d+1)) w)
      (Control.branch (call true (d+1)) (fun _ => dec (d+1))) t t (flag true xs) := by
  have a : Exec i (offset c j w) (offset c (j+(d+1)) w) (call true (d+1))
      t (updated true c j w xs t) (flag true xs) := remote i true d valid index len stored
  have b := remote_exec i d (valid_update true valid (by omega : j < r) len) index
    ((width true xs).trans len) (stores_of_agreement _ _ _ t (fun _ _ _ => rfl))
  unfold changeAt updated at b
  unfold Stores at stored
  rw [borrow_after_inc,pred_inc,RegisterLoop.overwrite _ _ _ _ (width true xs),stored] at b
  exact Exec.branching (fun _ => dec (d+1)) a b

/-- Underflow on a freshly allocated slot, including the empty register. -/
theorem allocated (c j d : Nat) (w : List Bool) :
    let last := j+(d+1)
    let M := (build c last).chain (dec (d+1)).runOn
    let zeros := List.replicate (widthAt c w) false
    ∃ v, M.FirstHalt w v ∧
      M.run w v = cell (LengthRegister.cursor w w.length (Nat.le_refl _))
        (rightLabel (states c last) ((dec (d+1)).exit true)) (offset c last w)
        (changeAt c j w zeros (bank c w (last+1))) ∧
      M.output w v = [] ∧ M.space w v ≤ offset c (last+1) w := by
  intro last M zeros
  obtain ⟨s,first,input,head,tape,out,bound⟩ := ready_bank c last w
  have e := remote_exec (LengthRegister.cursor w w.length (Nat.le_refl _)) d
    (bank_valid c (last+1) w) (Nat.lt_succ_self last) List.length_replicate
    (bank_slot c (last+1) w j (by unfold last; omega))
  have zero (k : Nat) : value (List.replicate k false) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ,value,ih]
  rw [(borrow_iff _).mpr (zero _)] at e
  obtain ⟨v,hv,eq,o,b⟩ := e.chain_run first input head tape
  exact ⟨v,hv,eq,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩

end ATL.Complexity.Decrement
