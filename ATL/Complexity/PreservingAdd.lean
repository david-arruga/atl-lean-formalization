import ATL.Complexity.Transfer

/-! Add into a destination while restoring the source and a zero workspace. -/
namespace ATL.Complexity.PreservingAdd
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop Transfer

/-- Count each successful unit move in the temporary slot. -/
def recordMove (tmp : Nat) (finished : Bool) : Routine :=
  if finished then pureFlag true else addOne tmp

def bodyCall (src dst tmp : Nat) :=
  Control.branch (Transfer.step src dst) (recordMove tmp)

def program (src dst tmp : Nat) :=
  Control.branch (untilTrue (bodyCall src dst tmp)) (fun _ => Transfer.program tmp src)

structure Positions (r a j b h : Nat) extends Slots r a j h where
  tmpSource : b ≠ a
  tmpTarget : b ≠ j
  tmpLeft : b < h

def leftEnd (c a j b : Nat) (w : List Bool) :=
  min (low c a j w) (offset c b w)

structure Triple (c r a j b : Nat) (w : List Bool) (t : Tape)
    (xs ys zs : List Bool) extends Data c r a j w t xs ys where
  tmpWidth : zs.length = widthAt c w
  tmp : Stores t (offset c b w) zs

def Frame (c a j b : Nat) (w : List Bool) (t u : Tape) : Prop :=
  ∀ x, Outside (offset c a w) (widthAt c w) x →
    Outside (offset c j w) (widthAt c w) x →
    Outside (offset c b w) (widthAt c w) x → u x = t x

variable {c r a j b h : Nat} {w : List Bool} {t u : Tape} {xs ys zs : List Bool}

theorem unique_bits (len : xs.length = ys.length) (eq : value xs = value ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases x <;> cases y <;> simp [value] at eq <;> first | omega | exact congrArg (List.cons _) (ih len (by omega))

def advanced (c a j b : Nat) (w : List Bool) (xs ys zs : List Bool) (t : Tape) :=
  updated true c b w zs (moved c a j w xs ys t)

theorem after_move (p : Positions r a j b h) (s : Triple c r a j b w t xs ys zs) :
    Data c r a j w (moved c a j w xs ys t) (Decrement.predBits xs) (digits true ys) ∧
    Stores (moved c a j w xs ys t) (offset c b w) zs :=
  ⟨s.toData.advance p.toSlots,
    (s.toData.frame p.distinct).other p.tmpSource p.tmpTarget s.tmpWidth s.tmp⟩

theorem advance (p : Positions r a j b h) (s : Triple c r a j b w t xs ys zs) :
    Triple c r a j b w (advanced c a j b w xs ys zs t)
      (Decrement.predBits xs) (digits true ys) (digits true zs) := by
  obtain ⟨d,_⟩ := after_move p s
  exact ⟨⟨valid_update true d.valid (Nat.lt_trans p.tmpLeft p.home) s.tmpWidth,
    d.sourceWidth,d.targetWidth,
    other_slot true s.tmpWidth p.tmpSource.symm d.sourceWidth d.source,
    other_slot true s.tmpWidth p.tmpTarget.symm d.targetWidth d.target⟩,
    (width true zs).trans s.tmpWidth,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)⟩

theorem step_frame (p : Positions r a j b h) (s : Triple c r a j b w t xs ys zs) :
    Frame c a j b w t (advanced c a j b w xs ys zs t) := by
  intro x xa xj xb
  rw [← s.tmpWidth] at xb
  exact (outside_write (after_move p s).2 (width true zs) xb).trans
    (s.toData.frame p.distinct x xa xj)

variable (i : Position w)

private theorem limit (p : Positions r a j b h) : leftEnd c a j b w ≤ offset c h w :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_of_lt p.tmpLeft)) _)

theorem advance_exec (p : Positions r a j b h) (s : Triple c r a j b w t xs ys zs)
    (pos : 0 < value xs) :
    Exec i (leftEnd c a j b w) (offset c h w) (bodyCall (h-a) (h-j) (h-b)) t
      (advanced c a j b w xs ys zs t) false := by
  have move := Silent.widen (move_positive i p.toSlots s.toData pos)
    (Nat.min_le_left _ (offset c b w)) (Nat.le_refl _)
  obtain ⟨d,z⟩ := after_move p s
  have inc := slot_call (i := i) true d.valid p.tmpLeft p.home s.tmpWidth z
    (Nat.min_le_right (low c a j w) _)
  have record := Exec.branching (fun _ => pureFlag false) inc (pure_exec false (limit p))
  exact Exec.branching (recordMove (h-b)) (b := false) (R := Transfer.step (h-a) (h-j)) move record


/-- The temporary value is the elapsed count. Only the destination can wrap. -/
def Invariant (c r a j b : Nat) (w : List Bool) (t : Tape)
    (x y rank elapsed : Nat) (u : Tape) : Prop :=
  ∃ as ds ts wraps, Triple c r a j b w u as ds ts ∧ Frame c a j b w t u ∧
    value as = rank ∧ value ts = elapsed ∧ rank + elapsed = x ∧
    value ds + wraps * 2^widthAt c w = y + elapsed

def Midpoint (c r a j b : Nat) (w : List Bool) (t : Tape)
    (x y count : Nat) (u : Tape) : Prop :=
  count = x+1 ∧ Frame c a j b w t u ∧
    ∃ ds ts, Triple c r a j b w u (List.replicate (widthAt c w) false) ds ts ∧
      value ts = x ∧ value ds = (x+y) % 2^widthAt c w

theorem progress (p : Positions r a j b h) {x y rank elapsed : Nat}
    (fit : x < 2^widthAt c w)
    (inv : Invariant c r a j b w t x y rank elapsed u) :
    ∃ v f, Exec i (leftEnd c a j b w) (offset c h w)
      (bodyCall (h-a) (h-j) (h-b)) u v f ∧
      (if f then Midpoint c r a j b w t x y (elapsed+1) v
       else ∃ m < rank, Invariant c r a j b w t x y m (elapsed+1) v) := by
  obtain ⟨src,dst,tmp,wraps,s,frame,rankEq,tmpEq,total,sum⟩ := inv
  by_cases zero : value src = 0
  · have stop := Silent.widen (stop_zero i p.toSlots s.toData zero)
      (Nat.min_le_left _ (offset c b w)) (Nat.le_refl _)
    have endRun : Exec i (leftEnd c a j b w) (offset c h w)
        (bodyCall (h-a) (h-j) (h-b)) u u true :=
      Exec.branching (recordMove (h-b)) (b := true) (R := Transfer.step (h-a) (h-j))
        stop (pure_exec true (limit p))
    have cleared := zero_digits src zero
    rw [s.sourceWidth] at cleared
    refine ⟨u,true,endRun,by omega,frame,dst,tmp,by rw [← cleared]; exact s,by omega,?_⟩
    have small := fits dst
    rw [s.targetWidth] at small
    rw [show x+y = value dst + wraps * 2^widthAt c w by omega,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  · have pos : 0 < value src := by omega
    have sub := (Decrement.positive src pos).2
    have noCarry : flag true tmp = false := by
      cases eq : flag true tmp with
      | false => rfl
      | true =>
        have overflow := (overflow_iff tmp).mp eq
        rw [s.tmpWidth] at overflow
        omega
    have add := succ_of_no_overflow tmp noCarry
    have inc := increment dst
    rw [s.targetWidth] at inc
    refine ⟨_,false,advance_exec i p s pos,rank-1,by omega,
      _,_,_,wraps+(flag true dst).toNat,advance p s,?_,by omega,by omega,by omega,?_⟩
    · intro l la lj lb
      exact (step_frame p s l la lj lb).trans (frame l la lj lb)
    · rw [Nat.add_mul]
      omega

theorem first_phase (p : Positions r a j b h)
    (s : Triple c r a j b w t xs ys (List.replicate (widthAt c w) false)) :
    ∃ u, Trace i (leftEnd c a j b w) (offset c h w) (bodyCall (h-a) (h-j) (h-b))
      t (value xs+1) u ∧ Midpoint c r a j b w t (value xs) (value ys) (value xs+1) u := by
  have init : Invariant c r a j b w t (value xs) (value ys) (value xs) 0 t :=
    ⟨_,_,_,0,s,fun _ _ _ _ => rfl,rfl,zeros _,rfl,by simp⟩
  have fit := fits xs
  rw [s.sourceWidth] at fit
  obtain ⟨k,u,trace,_,_,post⟩ := ranked (Invariant c r a j b w t (value xs) (value ys))
    (Midpoint c r a j b w t (value xs) (value ys)) (fun _ _ _ => progress i p fit) init
  rw [Nat.zero_add] at post
  have eq := post.1
  rw [eq] at trace post
  exact ⟨u,trace,post⟩


/-- Equal width and equal value determine the entire little-endian word. -/
private theorem agree_digits {p l : Nat} (old : Stores t p xs) (new : Stores u p xs)
    (inside : ¬ Outside p xs.length l) : u l = t l := by
  unfold Outside at inside
  apply Eq.trans (congrFun new.symm l)
  apply Eq.trans _ (congrFun old l)
  unfold layout
  exact local_body _ _ _ _ _ (by omega) (by omega)

theorem final_frame {v : Tape}
    (s : Triple c r a j b w t xs ys zs)
    (endState : Triple c r a j b w v xs ys' zs)
    (first : Frame c a j b w t u) (second : Unchanged c b a w u v) :
    Unchanged c j j w t v := by
  intro l lj _
  by_cases la : Outside (offset c a w) (widthAt c w) l
  · by_cases lb : Outside (offset c b w) (widthAt c w) l
    · exact (second l lb la).trans (first l la lj lb)
    · rw [← s.tmpWidth] at lb
      exact agree_digits s.tmp endState.tmp lb
  · rw [← s.sourceWidth] at la
    exact agree_digits s.source endState.source la

theorem modular_sum (p : Positions r a j b h)
    (s : Triple c r a j b w t xs ys (List.replicate (widthAt c w) false)) :
    ∃ v ds, Exec i (leftEnd c a j b w) (offset c h w)
      (program (h-a) (h-j) (h-b)) t v true ∧
      Triple c r a j b w v xs ds (List.replicate (widthAt c w) false) ∧
      value ds = (value xs + value ys) % 2^widthAt c w ∧ Unchanged c j j w t v := by
  obtain ⟨u,trace,_,first,ds,ts,mid,tsVal,dstVal⟩ := first_phase i p s
  have backSlots : Slots r b a h := ⟨p.tmpSource,p.tmpLeft,p.source,p.home⟩
  have backData : Data c r b a w u ts (List.replicate (widthAt c w) false) :=
    ⟨mid.valid,mid.tmpWidth,mid.sourceWidth,mid.tmp,mid.source⟩
  have fit := fits xs
  rw [s.sourceWidth] at fit
  obtain ⟨v,restored,back,data,total,second⟩ :=
    Transfer.exact_sum i backSlots backData (by rw [tsVal,zeros,Nat.add_zero]; exact fit)
  rw [tsVal,zeros,Nat.add_zero] at total
  have eq := unique_bits (data.targetWidth.trans s.sourceWidth.symm) total
  subst restored
  have endState : Triple c r a j b w v xs ds (List.replicate (widthAt c w) false) :=
    ⟨⟨data.valid,data.targetWidth,mid.targetWidth,data.target,
        second.other p.tmpTarget.symm p.distinct.symm mid.targetWidth mid.target⟩,
      data.sourceWidth,data.source⟩
  have le : leftEnd c a j b w ≤ low c b a w := by
    unfold leftEnd low
    omega
  have exec := Exec.branching (fun _ => Transfer.program (h-b) (h-a))
    trace.execution (Silent.widen back le (Nat.le_refl _))
  exact ⟨v,ds,exec,endState,dstVal,final_frame s endState first second⟩


theorem exact_sum (p : Positions r a j b h)
    (s : Triple c r a j b w t xs ys (List.replicate (widthAt c w) false))
    (fit : value xs + value ys < 2^widthAt c w) :
    ∃ v ds, Exec i (leftEnd c a j b w) (offset c h w)
      (program (h-a) (h-j) (h-b)) t v true ∧
      Triple c r a j b w v xs ds (List.replicate (widthAt c w) false) ∧
      value ds = value xs + value ys ∧ Unchanged c j j w t v := by
  obtain ⟨v,ds,exec,data,total,frame⟩ := modular_sum i p s
  rw [Nat.mod_eq_of_lt fit] at total
  exact ⟨v,ds,exec,data,total,frame⟩

/-- A zero destination always has enough room for the original word. -/
theorem copy (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (List.replicate (widthAt c w) false)
      (List.replicate (widthAt c w) false)) :
    ∃ v, Exec i (leftEnd c a j b w) (offset c h w)
      (program (h-a) (h-j) (h-b)) t v true ∧
      Triple c r a j b w v xs xs (List.replicate (widthAt c w) false) ∧
      Unchanged c j j w t v := by
  have fit := fits xs
  rw [s.sourceWidth] at fit
  obtain ⟨v,ds,exec,data,total,frame⟩ :=
    exact_sum i p s (by rw [zeros,Nat.add_zero]; exact fit)
  rw [zeros,Nat.add_zero] at total
  have eq := unique_bits (data.targetWidth.trans s.sourceWidth.symm) total
  subst ds
  exact ⟨v,exec,data,frame⟩

/-- A preceding computation supplies the initial registers and home marker.
No further space is charged, including when the destination wraps. -/
theorem chain_sum (p : Positions r a j b h)
    (s : Triple c r a j b w t xs ys (List.replicate (widthAt c w) false))
    {n : Nat} {M : Transducer n 1} {k : Nat} (first : M.FirstHalt w k)
    (input : (M.run w k).input = i) (head : (M.run w k).head = offset c h w)
    (tape : (M.run w k).tape = t) :
    let R := program (h-a) (h-j) (h-b)
    let N := M.chain R.runOn
    ∃ v u ds, N.FirstHalt w v ∧
      N.run w v = cell i (rightLabel n (R.exit true)) (offset c h w) u ∧
      Triple c r a j b w u xs ds (List.replicate (widthAt c w) false) ∧
      value ds = (value xs + value ys) % 2^widthAt c w ∧ Unchanged c j j w t u ∧
      N.output w v = M.output w k ∧ N.space w v = M.space w k := by
  obtain ⟨u,ds,exec,data,total,frame⟩ := modular_sum i p s
  obtain ⟨v,hv,eq,out,space⟩ := exec.chain_run first input head tape
  exact ⟨v,u,ds,hv,eq,data,total,frame,out,space⟩

/-- Allocate four slots from blank tape, increment the first and copy
its exact bit string to the second. The third is free for reuse. -/
theorem allocated_copy (c : Nat) (w : List Bool) :
    let M := (build c 3).chain (call true 3).runOn
    let N := M.chain (program 3 2 1).runOn
    let z := List.replicate (widthAt c w) false
    ∃ v, N.FirstHalt w v ∧ (N.run w v).head = offset c 3 w ∧
      Triple c 4 0 1 2 w (N.run w v).tape (digits true z) (digits true z) z ∧
      N.output w v = [] ∧ N.space w v ≤ offset c 4 w := by
  intro M N z
  let t := updated true c 0 w z (bank c w 4)
  have size : z.length = widthAt c w := List.length_replicate
  have data : Triple c 4 0 1 2 w t (digits true z) z z :=
    ⟨⟨valid_update true (bank_valid c 4 w) (by decide : 0 < 4) size,
      (width true z).trans size,size,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl),
      other_slot true size (by decide : 1 ≠ 0) size (bank_slot c 4 w 1 (by decide))⟩,
      size,other_slot true size (by decide : 2 ≠ 0) size (bank_slot c 4 w 2 (by decide))⟩
  have p : Positions 4 0 1 2 3 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩
  obtain ⟨k,first,e,out,bound⟩ := allocated_call true c 0 2 w
  obtain ⟨u,exec,final,_⟩ := copy (LengthRegister.cursor w w.length (Nat.le_refl _)) p data
  obtain ⟨v,hv,eq,o,budget⟩ := exec.chain_run first (by rw [e]; rfl)
    (by rw [e]; rfl) (by rw [e]; rfl)
  refine ⟨v,hv,?_,?_,o.trans out,Nat.le_trans (Nat.le_of_eq budget) bound⟩
  · unfold N M
    rw [eq]
    rfl
  · unfold N M
    rw [eq]
    exact final

end ATL.Complexity.PreservingAdd
