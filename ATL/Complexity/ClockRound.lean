import ATL.Complexity.ClockPower

/-! Round a positive binary register to the clock horizon in two sweeps. -/
namespace ATL.Complexity.ClockRound
open BinaryCounter Transducer RegisterAccess RegisterMove Adjacent
open ClaimGame.Stream (deadline)

def seen : List Bool → Bool
  | [] => false
  | b::bs => b || seen bs

def fill : List Bool → List Bool
  | [] => []
  | b::bs => seen (b::bs) :: fill bs

@[simp] theorem length_fill (xs : List Bool) : (fill xs).length = xs.length := by
  induction xs <;> simp_all [fill]

theorem seen_iff (xs : List Bool) : seen xs = false ↔ value xs = 0 := by
  induction xs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [seen,value,ih] <;> omega

theorem fill_zero (xs : List Bool) (z : value xs = 0) : value (fill xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [fill,value,(seen_iff _).mpr z,ih (by rw [value] at z; omega)]
    rfl

theorem fill_positive (xs : List Bool) (pos : 0 < value xs) :
    value (fill xs) = Circular.horizon ((value xs).log2+1) := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    have on : seen (b::bs) = true := by
      have := seen_iff (b::bs)
      cases h : seen (b::bs) <;> simp_all
    rw [fill,value,on]
    by_cases h : value bs = 0
    · rw [fill_zero _ h]
      rw [value,h] at pos ⊢
      cases b
      · contradiction
      · rfl
    · rw [ih (by omega),value,Nat.log2_def (b.toNat + 2 * value bs)]
      have bit : b.toNat ≤ 1 := by cases b <;> decide
      rw [if_pos (by omega),show (b.toNat + 2 * value bs)/2 = value bs by omega]
      unfold Circular.horizon
      rw [Nat.pow_succ _ (Nat.log2 (value bs)+1)]
      have := Nat.two_pow_pos ((value bs).log2+1)
      simp only [Bool.toNat_true]
      omega

/-- State 1 seeks the delimiter. On return, states 2 and 3 record
whether any more significant digit was set. -/
def command (q : Fin 6) (s : Symbol 1) : Command 6 1 :=
  if q = 0 then ⟨1,.stay,s,.right,none⟩
  else if q = 1 then
    match s with
    | .input _ => ⟨1,.stay,s,.right,none⟩
    | _ => ⟨2,.stay,s,.left,none⟩
  else
    match s with
    | .input b =>
      let v := b || (q == 3)
      ⟨back v,.stay,.input v,.left,none⟩
    | _ => ⟨done (q == 3),.stay,s,.stay,none⟩

def control : Transducer 6 1 :=
  ⟨0,fun q => decide (4 ≤ q.val),fun q _ => command q⟩

variable {w : List Bool} (i : Position w)

private theorem tick_at (q : Fin 6) (j : Nat) (t : Tape)
    (s : Symbol 1) (h : q.val < 4) (e : t j = s) :
    control.tick (cfg i q j t) =
      let c := command q s
      (cfg i c.target (move j c.workMove) (put t j c.write),c.emit) := by
  simp only [tick,control,cfg,decide_eq_true_eq,if_neg (Nat.not_le_of_lt h),e]
  unfold command
  split
  · rfl
  split <;> cases s <;> rfl

private theorem scan (bs : List Bool) (t : Tape) (p j hi : Nat)
    (l : p < j) (r : j + bs.length ≤ hi) :
    Silent control p hi (cfg i 1 j (body j bs t))
      (cfg i (back (seen bs)) (j-1) (body j (fill bs) t)) := by
  induction bs generalizing j t with
  | nil =>
    have e : body j [] t j = .blank := by simp [body,put]
    refine .step (Nat.le_of_lt l) (by exact r)
      (show p ≤ j-1 by omega) (show j-1 ≤ hi by omega) ?_
    rw [tick_at i _ _ _ _ (by decide) e]
    change (cfg i 2 (j-1) (put (body j [] t) j .blank),none) = _
    rw [same _ _ _ e]
    rfl
  | cons b bs ih =>
    simp only [List.length_cons] at r
    have read (xs : List Bool) : body j (b::xs) t j = .input b := by
      rw [body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
      simp [put]
    have start : Silent control p hi (cfg i 1 j (body j (b::bs) t))
        (cfg i 1 (j+1) (body j (b::bs) t)) := by
      refine .step (Nat.le_of_lt l) (show j ≤ hi by omega) (show p ≤ j+1 by omega)
        (show j+1 ≤ hi by omega) ?_
      rw [tick_at i _ _ _ _ (by decide) (read bs)]
      change (cfg i 1 (j+1) (put _ j (.input b)),none) = _
      rw [same _ _ _ (read bs)]
    have mid := ih (put t j (.input b)) (j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at mid
    apply (start.trans mid).trans
    refine .step (Nat.le_of_lt l) (show j ≤ hi by omega) (show p ≤ j-1 by omega)
      (show j-1 ≤ hi by omega) ?_
    change control.tick (cfg i (back (seen bs)) j (body j (b::fill bs) t)) = _
    rw [tick_at i _ _ _ _ (by cases seen bs <;> decide) (read (fill bs))]
    have setBit : put (body j (b::fill bs) t) j (.input (seen (b::bs))) =
        body j (fill (b::bs)) t :=
      BinaryCounter.overwrite _ _ _ _ _ _ (Nat.lt_succ_self j)
    simp only [seen] at setBit ⊢
    cases h : seen bs <;> cases b <;> rw [h] at setBit <;>
      exact congrArg (fun u => (cfg i _ (j-1) u,none)) setBit

theorem segment (p : Nat) (bs : List Bool) (t : Tape) :
    Silent control p (p + bs.length + 1)
      (cfg i 0 p (layout p bs t))
      (cfg i (done (seen bs)) p (layout p (fill bs) t)) := by
  have entry : Silent control p (p + bs.length + 1)
      (cfg i 0 p (layout p bs t)) (cfg i 1 (p+1) (layout p bs t)) := by
    refine .step (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega)
      (Nat.le_succ _) (show p+1 ≤ p + bs.length + 1 by omega) ?_
    rw [tick_at i _ _ _ _ (by decide) (marker p bs t)]
    change (cfg i 1 (p+1) (put (layout p bs t) p (.work 0)),none) = _
    rw [same _ _ _ (marker p bs t)]
  have mid := scan i bs (put t p (.work 0)) p (p+1) (p + bs.length + 1)
    (Nat.lt_succ_self p) (by omega)
  rw [Nat.add_sub_cancel] at mid
  apply (entry.trans mid).trans
  refine .step (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega)
    (Nat.le_refl _) (show p ≤ p + bs.length + 1 by omega) ?_
  have e := marker p (fill bs) t
  unfold layout at e
  rw [tick_at i _ _ _ _ (by cases seen bs <;> decide) e]
  cases seen bs <;>
    change (cfg i _ p (put (layout p (fill bs) t) p (.work 0)),none) = _ <;>
    rw [same _ _ _ (marker p (fill bs) t)] <;> rfl


def localRound : Routine where
  n := 6
  runOn := control
  exit := done
  readFlag q := q == 5
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

def routine : Nat → Routine
  | 0 => localRound
  | d+1 => (routine d).farther

variable {c r j : Nat} {bs : List Bool} {t : Tape}

def rounded (c j : Nat) (w : List Bool) (bs : List Bool) (t : Tape) :=
  layout (offset c j w) (fill bs) t

theorem valid_round (valid : Valid c r w t) (hj : j < r)
    (len : bs.length = widthAt c w) : Valid c r w (rounded c j w bs t) :=
  valid.replace ⟨j,hj⟩ _ ((length_fill bs).trans len)

theorem access (d : Nat) (valid : Valid c r w t) (index : j+d < r)
    (len : bs.length = widthAt c w) (stored : Stores t (offset c j w) bs)
    (hi : Nat) (endSlot : offset c j w + widthAt c w + 1 ≤ hi)
    (start : offset c (j+d) w ≤ hi) :
    let R := routine d
    Silent R.runOn (offset c j w) hi (cell i R.runOn.start (offset c (j+d) w) t)
      (cell i (R.exit (seen bs)) (offset c (j+d) w) (rounded c j w bs t)) := by
  induction d generalizing hi with
  | zero =>
    have step := segment i (offset c j w) bs t
    unfold Stores at stored
    rw [stored,len] at step
    exact step.widen (Nat.le_refl _) endSlot
  | succ d ih =>
    have mono : offset c j w ≤ offset c (j+d) w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : j ≤ j+d)) _
    have next : offset c (j+(d+1)) w = offset c (j+d) w + widthAt c w + 2 :=
      stride c (j+d) w
    have current := ih (by omega) (offset c (j+(d+1)) w) (by omega) (by omega)
    have new := valid_round valid (by omega : j < r) len
    have go := wrap i (routine d) (seen bs)
      (valid.neighbours (j+d) index) (new.neighbours (j+d) index) mono current
    exact go.widen (Nat.le_refl _) start

theorem remote (d : Nat) (valid : Valid c r w t) (index : j+(d+1) < r)
    (len : bs.length = widthAt c w) (stored : Stores t (offset c j w) bs) :
    let R := routine (d+1)
    let home := offset c (j+(d+1)) w
    Silent R.runOn (offset c j w) home (cell i R.runOn.start home t)
      (cell i (R.exit (seen bs)) home (rounded c j w bs t)) := by
  have mono : offset c j w ≤ offset c (j+d) w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : j ≤ j+d)) _
  apply access i (d+1) valid index len stored _ _ (Nat.le_refl _)
  have := stride c (j+d) w
  change offset c j w + widthAt c w + 1 ≤ offset c (j+d+1) w
  omega


open RegisterBranch

/-- Only one slot may change. The frame includes the original length. -/
structure Holds (c j : Nat) (w : List Bool) (start t : Tape) (v : Nat) : Prop where
  valid : Valid c 5 w t
  data : ∃ xs, xs.length = widthAt c w ∧ Stores t (offset c j w) xs ∧ value xs = v
  frame : ∀ x, Transfer.Outside (offset c j w) (widthAt c w) x → t x = start x

variable {start : Tape} {v : Nat}

private theorem replace {ys : List Bool} (s : Holds c j w start t v) (hj : j < 4)
    (len : ys.length = widthAt c w) :
    Holds c j w start (layout (offset c j w) ys t) (value ys) := by
  obtain ⟨xs,size,old,_⟩ := s.data
  refine ⟨s.valid.replace ⟨j,by omega⟩ ys len,
    ⟨ys,len,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl),rfl⟩,?_⟩
  intro x away
  exact (Transfer.outside_write old (len.trans size.symm) (by rwa [size])).trans (s.frame x away)

theorem subtract (s : Holds c 0 w start t (v+1)) :
    ∃ u f, Exec i (offset c 0 w) (offset c 4 w) (Decrement.dec 4) t u f ∧
      Holds c 0 w start u v := by
  obtain ⟨xs,len,old,val⟩ := s.data
  have h := replace (ys := Decrement.predBits xs) s (by decide) (by simpa)
  rw [(Decrement.positive xs (by omega)).2,val,Nat.add_sub_cancel] at h
  exact ⟨_,_,Decrement.remote_exec i 3 s.valid (by decide : 0+(3+1) < 5) len old,h⟩

def ensure (d : Nat) (b : Bool) := if b then pureFlag false else call true d
def normalize (d : Nat) := Control.branch (routine d) (ensure d)

theorem normalize_run (s : Holds c j w start t v) (hj : j < 4)
    (room : 1 < 2^widthAt c w) :
    ∃ u, Exec i (offset c j w) (offset c 4 w) (normalize (4-j)) t u false ∧
      Holds c j w start u (Circular.horizon ((max 1 v).log2+1)) := by
  obtain ⟨xs,len,old,val⟩ := s.data
  have run := remote i (4-j-1) s.valid (show j+(4-j-1+1) < 5 by omega) len old
  rw [show 4-j-1+1 = 4-j by omega,show j+(4-j) = 4 by omega] at run
  have test : Exec i (offset c j w) (offset c 4 w) (routine (4-j)) t
      (rounded c j w xs t) (seen xs) := run
  have size := (length_fill xs).trans len
  have data := replace s hj size
  cases eq : seen xs with
  | true =>
    have pos : 0 < value xs := by
      have := seen_iff xs
      simp [eq] at this
      omega
    rw [fill_positive xs pos,val] at data
    rw [Nat.max_eq_right (by omega : 1 ≤ v)]
    rw [eq] at test
    have mono : offset c j w ≤ offset c 4 w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : j ≤ 4)) _
    exact ⟨_,Exec.branching (ensure (4-j)) test (pure_exec false mono),data⟩
  | false =>
    have z := (seen_iff xs).mp eq
    have zero := fill_zero xs z
    have stored : Stores (rounded c j w xs t) (offset c j w) (fill xs) :=
      stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)
    have inc := slot_call (i := i) true data.valid hj (by decide) size stored (Nat.le_refl _)
    have no : flag true (fill xs) = false := by
      cases h : flag true (fill xs) with
      | false => rfl
      | true =>
        have bad := (overflow_iff _).mp h
        rw [size] at bad
        omega
    have last := replace data hj ((width true (fill xs)).trans size)
    rw [succ_of_no_overflow _ no,zero] at last
    rw [eq] at test
    rw [no] at inc
    rw [Nat.max_eq_left (by omega : v ≤ 1)]
    exact ⟨_,Exec.branching (ensure (4-j)) test inc,last⟩

def target (k : Nat) := if k = 0 then 0 else ClockPower.slot (ClockPower.odd k)

def program (k : Nat) :=
  if k = 0 then Control.branch (Decrement.dec 4) (fun _ =>
    Control.branch (Decrement.dec 4) (fun _ => normalize 4))
  else normalize (4-target k)

theorem convert {k : Nat} (p : ClockPower.Ready c k w t) :
    ∃ u, Exec i (offset c (target k) w) (offset c 4 w) (program k) t u false ∧
      Holds c (target k) w t u (deadline k w.length) := by
  obtain ⟨xs,ys,s,power,base⟩ := p.registers
  have room := fits ys
  rw [s.add.sourceWidth,base] at room
  by_cases hk : k = 0
  · subst k
    have initial : Holds c 0 w t t (w.length+2) :=
      ⟨s.add.valid,⟨ys,s.add.sourceWidth,s.add.source,base⟩,fun _ _ => rfl⟩
    obtain ⟨u,_,a,mid⟩ := subtract i initial
    obtain ⟨v,_,b,last⟩ := subtract i mid
    obtain ⟨z,run,h⟩ := normalize_run i last (by decide) (by omega)
    unfold deadline Circular.bits
    rw [Nat.pow_zero,show max 1 (max w.length 1) = max 1 w.length by omega]
    exact ⟨z,Exec.branching _ a (Exec.branching _ b run),h⟩
  · have initial : Holds c (target k) w t t ((w.length+2)^k) := by
      rw [target,if_neg hk]
      exact ⟨s.add.valid,⟨xs,s.len,s.counter,power⟩,fun _ _ => rfl⟩
    have left : target k < 4 := by
      rw [target,if_neg hk]
      exact (ClockPower.positions _).multiplierLeft
    have lower : w.length+2 ≤ (w.length+2)^k := by
      simpa using Nat.pow_le_pow_right (n := w.length+2) (by omega) (show 1 ≤ k by omega)
    unfold program deadline Circular.bits
    rw [if_neg hk,Nat.max_eq_right (by omega : w.length ≤ (w.length+2)^k)]
    exact normalize_run i initial left (by omega)

def machine (c k : Nat) := (ClockPower.machine c k).chain (program k).runOn

open ClaimGame.Stream (ceiling)

/-- The output register depends only on the fixed exponent. All cells
outside its digits agree with the tape at the end of the power stage. -/
theorem stream_deadline (n a k : Nat) :
    ∃ c : Nat, ∀ w : List Bool,
      let M := machine c k
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      ∃ v t, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
        (M.run w v).head = offset c 4 w ∧ ClockPower.Ready c k w t ∧
        Holds c (target k) w t (M.run w v).tape (deadline k w.length) ∧
        M.output w v = [] ∧ M.space w v ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := ClockPower.stream_power n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,v,hv,pos,head,p,out,bound⟩ := all w
  obtain ⟨u,run,h⟩ := convert 0 p
  obtain ⟨z,hz,eq,o,b⟩ := run.chain_run hv pos head rfl
  refine ⟨cap,z,_,hz,?_,?_,p,?_,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · rfl
  · exact h

end ATL.Complexity.ClockRound
