import ATL.Complexity.ClaimAdvance

/-! Nondestructive comparison of time with the first excluded time. -/
namespace ATL.Complexity.TimeBoundary
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop Transfer PreservingAdd

/-- Move a unit of the reference counter into scratch. Each successful
move subtracts one from the candidate, even when it borrows. -/
def adjust (candidate : Nat) (done : Bool) :=
  if done then pureFlag true else
    Control.branch (Decrement.dec candidate) (fun _ => pureFlag false)

def bodyCall (src tmp candidate : Nat) :=
  Control.branch (Transfer.step src tmp) (adjust candidate)

variable {c r a j b h : Nat} {w : List Bool} {t u : Tape} {xs ys zs : List Bool}

private theorem lower (c j : Nat) (w : List Bool) : offset c 0 w ≤ offset c j w := by
  unfold offset
  omega

variable (i : Position w)

private theorem dec_at (valid : Valid c r w t) (left : j < h) (bound : h < r)
    (len : ys.length = widthAt c w) (stored : Stores t (offset c j w) ys) :
    Exec i (offset c 0 w) (offset c h w) (Decrement.dec (h-j)) t
      (Decrement.changeAt c j w ys t) (Decrement.borrow ys) := by
  have d := Decrement.remote_exec i (h-j-1) valid (show j+(h-j-1+1) < r by omega) len stored
  rw [show h-j-1+1 = h-j by omega,show j+(h-j) = h by omega] at d
  exact d.widen (lower _ _ _) (Nat.le_refl _)

/-- The scratch counter grows without overflow. The last equality
records every modular borrow of the candidate. -/
theorem subtract_trace (p : Positions r a j b h)
    (s : Triple c r a j b w t xs ys zs)
    (fit : value xs + value ys < 2^widthAt c w) :
    ∃ v ds ts, Trace i (offset c 0 w) (offset c h w) (bodyCall (h-a) (h-j) (h-b))
      t (value xs+1) v ∧ Frame c a j b w t v ∧
      Triple c r a j b w v (Multiply.cleared c w) ds ts ∧
      value ds = value xs + value ys ∧
      ∃ wraps, value ts + value xs = value zs + wraps * 2^widthAt c w := by
  have le : offset c 0 w ≤ low c a j w := Nat.le_min.mpr ⟨lower _ _ _,lower _ _ _⟩
  induction n : value xs generalizing xs ys zs t with
  | zero =>
    have stop := (stop_zero i p.toSlots s.toData n).widen le (Nat.le_refl _)
    have z := zero_digits xs n
    rw [s.sourceWidth] at z
    refine ⟨t,ys,zs,.last (Exec.branching (adjust (h-b)) (R := Transfer.step (h-a) (h-j))
      (b := true) stop (pure_exec true (lower _ _ _))),fun _ _ _ _ => rfl,?_,by omega,
      0,by simp⟩
    unfold Multiply.cleared
    rwa [← z]
  | succ m ih =>
    have pos : 0 < value xs := by omega
    have move := (move_positive i p.toSlots s.toData pos).widen le (Nat.le_refl _)
    obtain ⟨d,tmp⟩ := after_move p s
    have dec := dec_at i d.valid p.tmpLeft p.home s.tmpWidth tmp
    have run : Exec i (offset c 0 w) (offset c h w) (bodyCall (h-a) (h-j) (h-b)) t
        (Decrement.changeAt c b w zs (moved c a j w xs ys t)) false :=
      Exec.branching (adjust (h-b)) (R := Transfer.step (h-a) (h-j)) (b := false) move
        (Exec.branching (fun _ => pureFlag false) dec (pure_exec false (lower _ _ _)))
    have next : Triple c r a j b w (Decrement.changeAt c b w zs (moved c a j w xs ys t))
        (Decrement.predBits xs) (digits true ys) (Decrement.predBits zs) :=
      ⟨⟨Decrement.valid_after d.valid (Nat.lt_trans p.tmpLeft p.home) s.tmpWidth,
        d.sourceWidth,d.targetWidth,
        Decrement.other p.tmpSource.symm s.tmpWidth d.sourceWidth d.source,
        Decrement.other p.tmpTarget.symm s.tmpWidth d.targetWidth d.target⟩,
        (Decrement.length_pred zs).trans s.tmpWidth,Decrement.target⟩
    have sub := (Decrement.positive xs pos).2
    have no : flag true ys = false := by
      cases f : flag true ys with
      | false => rfl
      | true =>
        have bad := (overflow_iff ys).mp f
        rw [s.targetWidth] at bad
        omega
    have inc := succ_of_no_overflow ys no
    obtain ⟨v,ds,ts,tail,fr,endState,total,q,eq⟩ := ih next (by omega) (by omega)
    have ar := Decrement.arithmetic zs
    rw [s.tmpWidth] at ar
    refine ⟨v,ds,ts,.more run tail,?_,endState,by omega,
      q+(Decrement.borrow zs).toNat,by rw [Nat.add_mul]; omega⟩
    intro x xa xj xb
    exact (fr x xa xj xb).trans ((outside_write tmp (Decrement.length_pred zs)
      (by rwa [s.tmpWidth])).trans (s.toData.frame p.distinct x xa xj))

/-- Reference and scratch exchange roles on the return trip. -/
def restore (src tmp candidate : Nat) :=
  untilTrue (PreservingAdd.bodyCall tmp candidate src)

private theorem same_tape (s : Triple c r a j b w t xs ys zs)
    (endState : Triple c r j b a w u ys zs xs)
    (fr : Frame c a j b w t u) : u = t := by
  funext x
  by_cases ha : Outside (offset c a w) (widthAt c w) x
  · by_cases hj : Outside (offset c j w) (widthAt c w) x
    · by_cases hb : Outside (offset c b w) (widthAt c w) x
      · exact fr x ha hj hb
      · exact agree_digits s.tmp endState.target (by rwa [s.tmpWidth])
    · exact agree_digits s.target endState.source (by rwa [s.targetWidth])
  · exact agree_digits s.source endState.tmp (by rwa [s.sourceWidth])

/-- Subtract the reference, run the inner test with reference and
scratch interchanged, then undo the move and retain the answer. -/
def addReference (src tmp candidate : Nat) (inner : Routine) :=
  Control.branch (untilTrue (bodyCall src tmp candidate)) (fun _ =>
    Control.branch inner (fun result =>
      Control.branch (restore src tmp candidate) (fun _ => pureFlag result)))

def addUnit (candidate : Nat) (inner : Routine) :=
  Control.branch (Decrement.dec candidate) (fun _ =>
    Control.branch inner (fun result =>
      Control.branch (call true candidate) (fun _ => pureFlag result)))

theorem shift_eq {x y z d B : Nat} (fit : d+x < B) (small : z < B)
    (eq : (x+z) % B = y) : z = d ↔ y = d+x := by
  constructor
  · intro h
    rw [h,Nat.add_comm,Nat.mod_eq_of_lt fit] at eq
    exact eq.symm
  · intro h
    rw [h] at eq
    by_cases lt : x+z < B
    · rw [Nat.mod_eq_of_lt lt] at eq
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega

theorem reference_run {d : Nat} {inner : Routine}
    (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (Multiply.cleared c w) zs)
    (fit : d + value xs < 2^widthAt c w)
    (test : ∀ u ts, Triple c r j a b w u xs (Multiply.cleared c w) ts →
      Exec i (offset c 0 w) (offset c h w) inner u u (decide (value ts = d))) :
    Exec i (offset c 0 w) (offset c h w) (addReference (h-a) (h-j) (h-b) inner) t t
      (decide (value zs = d + value xs)) := by
  have small := fits zs
  rw [s.tmpWidth] at small
  have zero : value (Multiply.cleared c w) = 0 := zeros _
  obtain ⟨u,ds,ts,trace,fr,mid,total,q,eq⟩ :=
    subtract_trace i p s (by omega)
  rw [zero,Nat.add_zero] at total
  have same := unique_bits (mid.targetWidth.trans s.sourceWidth.symm) total
  subst ds
  have modEq : (value xs + value ts) % 2^widthAt c w = value zs := by
    rw [Nat.add_comm,eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]
  have lt := fits ts
  rw [mid.tmpWidth] at lt
  have innerRun := test u ts
    ⟨⟨mid.valid,mid.targetWidth,mid.sourceWidth,mid.target,mid.source⟩,mid.tmpWidth,mid.tmp⟩
  simp only [shift_eq fit lt modEq] at innerRun
  have rev : Positions r j b a h :=
    ⟨⟨p.tmpTarget.symm,p.target,p.tmpLeft,p.home⟩,p.distinct,p.tmpSource.symm,p.source⟩
  have back : Triple c r j b a w u xs ts (Multiply.cleared c w) :=
    ⟨⟨mid.valid,mid.targetWidth,mid.tmpWidth,mid.target,mid.tmp⟩,mid.sourceWidth,mid.source⟩
  obtain ⟨v,run,_,fr',ys,bs,final,src,dst⟩ := first_phase i rev back
  have orig := unique_bits (final.tmpWidth.trans s.sourceWidth.symm) src
  have orig' := unique_bits (final.targetWidth.trans s.tmpWidth.symm) (dst.trans modEq)
  subst bs ys
  have restored : v = t := same_tape s final (fun x ha hj hb =>
    (fr' x hj hb ha).trans (fr x ha hj hb))
  subst v
  have ret : Exec i (offset c 0 w) (offset c h w) (restore (h-a) (h-j) (h-b)) u t true :=
    Silent.widen run.execution (by unfold leftEnd low offset; omega) (Nat.le_refl _)
  unfold addReference
  apply Exec.branching _ trace.execution
  apply Exec.branching _ innerRun
  exact Exec.branching _ ret (pure_exec _ (lower _ _ _))

theorem unit_run {d : Nat} {inner : Routine}
    (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (Multiply.cleared c w) zs)
    (fit : d + 1 < 2^widthAt c w)
    (test : ∀ u ts, Triple c r a j b w u xs (Multiply.cleared c w) ts →
      Exec i (offset c 0 w) (offset c h w) inner u u (decide (value ts = d))) :
    Exec i (offset c 0 w) (offset c h w) (addUnit (h-b) inner) t t
      (decide (value zs = d + 1)) := by
  let u := Decrement.changeAt c b w zs t
  have dec := dec_at i s.valid p.tmpLeft p.home s.tmpWidth s.tmp
  have mid : Triple c r a j b w u xs (Multiply.cleared c w) (Decrement.predBits zs) :=
    ⟨⟨Decrement.valid_after s.valid (Nat.lt_trans p.tmpLeft p.home) s.tmpWidth,
      s.sourceWidth,s.targetWidth,
      Decrement.other p.tmpSource.symm s.tmpWidth s.sourceWidth s.source,
      Decrement.other p.tmpTarget.symm s.tmpWidth s.targetWidth s.target⟩,
      (Decrement.length_pred zs).trans s.tmpWidth,Decrement.target⟩
  have run := test _ _ mid
  have eq : value (Decrement.predBits zs) = d ↔ value zs = d + 1 := by
    by_cases zero : value zs = 0
    · have bad := (Decrement.underflow zs zero).2
      rw [s.tmpWidth] at bad
      omega
    · have sub := (Decrement.positive zs (by omega)).2
      omega
  simp only [eq] at run
  have inc := slot_call (i := i) true mid.valid p.tmpLeft p.home mid.tmpWidth mid.tmp
    (lower _ _ _)
  have old : layout (offset c b w) zs t = t := s.tmp
  unfold updated u Decrement.changeAt at inc
  rw [Decrement.inc_pred,overwrite _ _ _ _ (Decrement.length_pred zs),old] at inc
  unfold addUnit
  apply Exec.branching _ dec
  apply Exec.branching _ run
  exact Exec.branching _ inc (pure_exec _ (lower _ _ _))

def compare (src tmp candidate : Nat) :=
  addReference src tmp candidate (call false candidate)

theorem equal_run (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (Multiply.cleared c w) zs) :
    Exec i (offset c 0 w) (offset c h w) (compare (h-a) (h-j) (h-b)) t t
      (decide (value zs = value xs)) := by
  have fit := fits xs
  rw [s.sourceWidth] at fit
  have run : Exec i (offset c 0 w) (offset c h w)
      (addReference (h-a) (h-j) (h-b) (call false (h-b))) t t
      (decide (value zs = 0 + value xs)) := by
    apply reference_run i p s (by omega)
    intro u ts mid
    have test := slot_call (i := i) false mid.valid p.tmpLeft p.home mid.tmpWidth mid.tmp
      (lower _ _ _)
    have old : layout (offset c b w) ts u = u := mid.tmp
    have flagEq : flag false ts = decide (value ts = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [zero_iff,decide_eq_true_eq]
    unfold updated at test
    rw [test_digits,old,flagEq] at test
    exact test
  rw [Nat.zero_add] at run
  exact run

def successor (src tmp candidate : Nat) :=
  addUnit candidate (compare src tmp candidate)

/-- The extra decrement implements equality to the successor of the
reference. If the candidate is zero, wraparound cannot match the
reference because its successor fits in the register. -/
theorem successor_run (p : Positions r a j b h)
    (s : Triple c r a j b w t xs (Multiply.cleared c w) zs)
    (fit : value xs + 1 < 2^widthAt c w) :
    Exec i (offset c 0 w) (offset c h w) (successor (h-a) (h-j) (h-b)) t t
      (decide (value zs = value xs + 1)) := by
  exact unit_run i p s fit (fun _ _ mid => equal_run i p mid)

open ClaimAddress ClaimInit ClaimGame.Stream

def program (k : Nat) := successor (4-ClockRound.target k) 1 (4-timeSlot k)

theorem time_test {n a k time addr : Nat} (s : Ready c k w t time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Exec i (offset c 0 w) (offset c 4 w) (program k) t t
      (decide (time = deadline k w.length + 1)) := by
  obtain ⟨slots,ne,_,lt⟩ := positions k
  obtain ⟨ds,len,clock,val⟩ := s.clock
  obtain ⟨bs,size,timer,eq⟩ := s.counters.timeData
  have p : Positions 5 (ClockRound.target k) 3 (timeSlot k) 4 :=
    ⟨⟨by omega,by omega,by decide,by decide⟩,ne,slots.tmpTarget,slots.tmpLeft⟩
  have data : Triple c 5 (ClockRound.target k) 3 (timeSlot k) w t ds
      (Multiply.cleared c w) bs :=
    ⟨⟨s.counters.valid,len,List.length_replicate,clock,s.counters.scratch⟩,size,timer⟩
  have run := successor_run i p data (by rw [val]; exact (capacity _ _ _ cap).1)
  rw [eq,val] at run
  exact run

theorem chain_test {z n a k time addr start : Nat} {M : Transducer z 1}
    (first : M.FirstHalt w start) (head : (M.run w start).head = offset c 4 w)
    (s : Ready c k w (M.run w start).tape time addr)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    let R := program k
    let N := M.chain R.runOn
    ∃ d, N.FirstHalt w d ∧ N.run w d = cell (M.run w start).input
      (rightLabel z (R.exit (decide (time = deadline k w.length + 1))))
      (offset c 4 w) (M.run w start).tape ∧
      N.output w d = M.output w start ∧ N.space w d = M.space w start :=
  (time_test (M.run w start).input s cap).chain_run first rfl head rfl

/-- The address boundary is still supplied by the caller. After
rollover, the returned flag tells whether the claim block has ended. -/
def finishSlice (k : Nat) :=
  Control.branch (ClaimAdvance.nextSlice k) (fun _ => program k)

theorem finish_slice {n a k time : Nat}
    (s : Ready c k w t time (Circular.width (deadline k w.length)))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : time ≤ deadline k w.length) :
    ∃ u, Exec i (offset c 0 w) (offset c 4 w) (finishSlice k) t u
      (decide (time = deadline k w.length)) ∧ Ready c k w u (time+1) 0 := by
  obtain ⟨v,run,ok⟩ := ClaimAdvance.rollover i s cap lt
  have check := time_test i ok cap
  simp only [Nat.succ.injEq] at check
  exact ⟨v,Exec.branching (fun _ => program k) run check,ok⟩

end ATL.Complexity.TimeBoundary
