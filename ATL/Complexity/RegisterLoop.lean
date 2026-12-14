import ATL.Complexity.RegisterBranch

/-! Terminating iteration of a silent Boolean routine within a fixed interval. -/
namespace ATL.Complexity.RegisterLoop
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch

/-- A false exit jumps back to the original start. A true exit is retained. -/
def route (R : Routine) (q : Fin R.n) : Fin R.n :=
  if q = R.exit false then R.runOn.start else q

def untilTrue (R : Routine) : Routine where
  n := R.n
  runOn := { R.runOn with
    transition := fun q a s => retarget (route R) (R.runOn.transition q a s) }
  exit := R.exit
  readFlag := R.readFlag
  live := R.live
  final := R.final
  decode := R.decode

theorem simulation (R : Routine) :
    (untilTrue R).runOn.Simulates R.runOn (route R) := by
  intro w z live
  have ne : z.control ≠ R.exit false := by
    intro e
    rw [e,R.final] at live
    contradiction
  have eq : route R z.control = z.control := by simp [route,ne]
  simp only [tick,relabel,untilTrue,eq,live,Bool.false_eq_true,if_false,retarget]

variable {w : List Bool} {i : Position w} {lo home : Nat} {R : Routine}
  {t u v : Tape} {n : Nat}

/-- Count completed calls to the body, including the final true call.
The count is a proof index and occupies no work cells. -/
inductive Trace (i : Position w) (lo home : Nat) (R : Routine) :
    Tape → Nat → Tape → Prop where
  | last {t u : Tape} : Exec i lo home R t u true → Trace i lo home R t 1 u
  | more {t u v : Tape} {n : Nat} : Exec i lo home R t u false → Trace i lo home R u n v →
      Trace i lo home R t (n+1) v

private theorem transfer {b : Bool} (h : Exec i lo home R t u b) :
    Silent (untilTrue R).runOn lo home
      (cell i R.runOn.start home t) (cell i (route R (R.exit b)) home u) := by
  have a := Silent.transfer h (simulation R) (by
    intro e
    exact R.distinct b (congrArg Internal.control e))
  have start : route R R.runOn.start = R.runOn.start := by simp [route,R.distinct]
  rw [← start]
  exact a

theorem Trace.execution (h : Trace i lo home R t n u) :
    Exec i lo home (untilTrue R) t u true := by
  induction h with
  | last a =>
    have ne : R.exit true ≠ R.exit false := by
      intro e
      have := congrArg R.readFlag e
      simp only [R.decode] at this
      contradiction
    have z := transfer a
    rw [route,if_neg ne] at z
    exact z
  | more a _ ih =>
    have z := transfer a
    rw [route,if_pos rfl] at z
    exact z.trans ih

/-- Each false call strictly reduces the natural rank. Tracking elapsed
calls in the invariant also permits an exact count in the postcondition. -/
theorem ranked (Inv : Nat → Nat → Tape → Prop) (Post : Nat → Tape → Prop)
    (step : ∀ rank elapsed x, Inv rank elapsed x →
      ∃ y b, Exec i lo home R x y b ∧
        (if b then Post (elapsed+1) y else ∃ m < rank, Inv m (elapsed+1) y))
    {rank elapsed : Nat} (init : Inv rank elapsed t) :
    ∃ k y, Trace i lo home R t k y ∧ 0 < k ∧ k ≤ rank+1 ∧ Post (elapsed+k) y := by
  induction rank using Nat.strongRecOn generalizing elapsed t with
  | ind rank ih =>
    obtain ⟨y,b,run,next⟩ := step _ _ _ init
    cases b with
    | true => exact ⟨1,y,.last run,by decide,by omega,next⟩
    | false =>
      simp only [Bool.false_eq_true,if_false] at next
      obtain ⟨m,lt,inv⟩ := next
      obtain ⟨k,z,tail,_,bound,out⟩ := ih m lt inv
      refine ⟨k+1,z,.more run tail,by omega,by omega,?_⟩
      rw [show elapsed+(k+1) = elapsed+1+k by omega]
      exact out


/-- A same-width overwrite discards the previous contents, even at width zero. -/
theorem overwrite (p : Nat) (xs ys : List Bool) (t : Tape) (len : xs.length = ys.length) :
    layout p ys (layout p xs t) = layout p ys t := by
  funext j
  by_cases outsideSlot : j < p ∨ p+ys.length+1 < j
  · rw [frame _ _ _ _ outsideSlot,frame p ys t _ outsideSlot]
    exact frame _ _ _ _ (by omega)
  unfold layout
  by_cases e : j = p
  · subst j
    rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _)),
      outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
    simp [put]
  exact local_body _ _ _ _ _ (by omega) (by omega)

theorem zero_digits (bs : List Bool) (h : value bs = 0) :
    bs = List.replicate bs.length false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | true => simp [value] at h
    | false =>
      simp only [value,Bool.toNat_false] at h
      rw [List.length_cons,List.replicate_succ]
      exact congrArg (List.cons false) (ih (by omega))

variable {c r j : Nat} {xs : List Bool}

def cleared (c j : Nat) (w : List Bool) (t : Tape) :=
  layout (offset c j w) (List.replicate (widthAt c w) false) t

/-- At each call boundary only the selected digits may differ from
the initial tape. Neither arithmetic index is stored by the transducer. -/
def Inv (c j : Nat) (w : List Bool) (t : Tape) (initial rank elapsed : Nat) (u : Tape) : Prop :=
  ∃ ys, ys.length = widthAt c w ∧ u = layout (offset c j w) ys t ∧
    value ys = initial + elapsed ∧ rank + value ys = 2^(widthAt c w)

theorem reset_trace (i : Position w) (d : Nat) (valid : Valid c r w t)
    (index : j+(d+1) < r) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    Trace i (offset c j w) (offset c (j+(d+1)) w) (call true (d+1)) t
      (2^xs.length - value xs) (cleared c j w t) := by
  let k := widthAt c w
  let P := Inv c j w t (value xs)
  let Q := fun count u => value xs + count = 2^k ∧ u = cleared c j w t
  have init : P (2^k - value xs) 0 t := by
    have lt : value xs < 2^k := by rw [← show xs.length = k from len]; exact fits xs
    exact ⟨xs,len,stored.symm,rfl,Nat.sub_add_cancel (Nat.le_of_lt lt)⟩
  have step : ∀ n e x, P n e x →
      ∃ y b, Exec i (offset c j w) (offset c (j+(d+1)) w) (call true (d+1)) x y b ∧
        (if b then Q (e+1) y else ∃ m < n, P m (e+1) y) := by
    rintro n e x ⟨ys,hy,rfl,elapsed,remain⟩
    have good := valid.replace ⟨j,by omega⟩ ys hy
    have slot : Stores (layout (offset c j w) ys t) (offset c j w) ys :=
      stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
    have run := remote i true d good index hy slot
    unfold updated at run
    have size := (width true ys).trans hy
    rw [overwrite _ _ _ _ (width true ys).symm] at run
    refine ⟨_,_,run,?_⟩
    cases flagEq : flag true ys with
    | true =>
      have endVal := (overflow_iff ys).mp flagEq
      rw [hy] at endVal
      have zero := zero_digits _ (BinaryCounter.wrap ys flagEq)
      rw [size] at zero
      exact ⟨by unfold k; omega,by rw [zero]; rfl⟩
    | false =>
      have succ := succ_of_no_overflow ys flagEq
      have lt := fits (digits true ys)
      rw [size] at lt
      exact ⟨n-1,by omega,_,size,rfl,by omega,by omega⟩
  obtain ⟨count,y,trace,_,_,total,eq⟩ := ranked P Q step init
  have same : count = 2^xs.length - value xs := by rw [len]; unfold k at total; omega
  rw [← same,← eq]
  exact trace


/-- Increment until carry, including a full cycle when the slot already
contains zero. The fixed positive distance keeps the home marker to its right. -/
def reset (d : Nat) := untilTrue (call true (d+1))

theorem reset_exec (i : Position w) (d : Nat) (valid : Valid c r w t)
    (index : j+(d+1) < r) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    Exec i (offset c j w) (offset c (j+(d+1)) w) (reset d) t (cleared c j w t) true :=
  (reset_trace i d valid index len stored).execution

theorem cleared_valid (valid : Valid c r w t) (index : j < r) :
    Valid c r w (cleared c j w t) :=
  valid.replace ⟨j,index⟩ _ List.length_replicate

theorem cleared_target (c j : Nat) (w : List Bool) (t : Tape) :
    Stores (cleared c j w t) (offset c j w) (List.replicate (widthAt c w) false) :=
  stores_of_agreement _ _ _ t (fun _ _ _ => rfl)

theorem cleared_other {a : Nat} (ne : a ≠ j) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c a w) xs) :
    Stores (cleared c j w t) (offset c a w) xs := by
  apply stored.other
  rw [List.length_replicate,len]
  have mono (x y : Nat) (h : x < y) : offset c x w + widthAt c w + 2 ≤ offset c y w := by
    rw [← stride]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := mono a j lt
    omega
  · have := mono j a gt
    omega

/-- Starting on blank tape, allocate the bank and complete a full cycle
on slot j. Even the delimiter cells fit the original allocation budget. -/
theorem allocated_cycle (c j d : Nat) (w : List Bool) :
    let last := j+(d+1)
    let M := (build c last).chain (reset d).runOn
    ∃ v, M.FirstHalt w v ∧
      M.run w v = cell (LengthRegister.cursor w w.length (Nat.le_refl _))
        (rightLabel (states c last) ((reset d).exit true)) (offset c last w)
        (bank c w (last+1)) ∧
      M.output w v = [] ∧ M.space w v ≤ offset c (last+1) w := by
  intro last M
  obtain ⟨s,first,input,head,tape,out,bound⟩ := ready_bank c last w
  have slot := bank_slot c (last+1) w j (by unfold last; omega)
  have e := reset_exec (LengthRegister.cursor w w.length (Nat.le_refl _)) d
    (bank_valid c (last+1) w) (Nat.lt_succ_self last) List.length_replicate slot
  have back : cleared c j w (bank c w (last+1)) = bank c w (last+1) := slot
  rw [back] at e
  obtain ⟨v,hv,eq,o,b⟩ := e.chain_run first input head tape
  exact ⟨v,hv,eq,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩

end ATL.Complexity.RegisterLoop
