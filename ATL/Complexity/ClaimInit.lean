import ATL.Complexity.ClaimAddress

/-! Initialize the time and address counters from the game deadline. -/
namespace ATL.Complexity.ClaimInit
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open RegisterLoop ClaimAddress ClaimGame.Stream

variable {c r j h k : Nat} {w : List Bool} {t u : Tape} {xs : List Bool}

/-- Count down without moving the input head. The count includes the
final zero test and measures body calls, not individual machine ticks. -/
theorem countdown (i : Position w) (left : j < h) (bound : h < r)
    (valid : Valid c r w t) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs) :
    Trace i (offset c j w) (offset c h w) (InputLookup.step (h-j))
      t (value xs + 1) (RegisterLoop.cleared c j w t) := by
  induction n : value xs generalizing xs t
  all_goals
    have test := slot_call (i := i) false valid left bound len stored (Nat.le_refl _)
    have eq : layout (offset c j w) xs t = t := stored
    unfold updated at test
    rw [test_digits,eq] at test
  case zero =>
    rw [(zero_iff xs).mpr n] at test
    have mono : offset c j w ≤ offset c h w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt left)) _
    have zero := zero_digits xs n
    rw [len] at zero
    unfold RegisterLoop.cleared
    rw [← zero,eq]
    exact .last (Exec.branching (InputLookup.arm (h-j)) test (pure_exec true mono))
  case succ v ih =>
    have ne : flag false xs = false := by
      cases f : flag false xs with
      | false => rfl
      | true => have := (zero_iff _).mp f; omega
    rw [ne] at test
    have dec := Decrement.remote_exec i (h-j-1) valid (show j+(h-j-1+1) < r by omega) len stored
    obtain ⟨borrow,val⟩ := Decrement.positive xs (by omega)
    rw [show h-j-1+1 = h-j by omega,show j+(h-j) = h by omega,borrow] at dec
    have sz := (Decrement.length_pred xs).trans len
    have tail := ih (Decrement.valid_after valid (Nat.lt_trans left bound) len)
      sz Decrement.target (by omega)
    unfold RegisterLoop.cleared Decrement.changeAt at tail
    rw [overwrite _ _ _ _ (sz.trans List.length_replicate.symm)] at tail
    exact .more (Exec.branching (InputLookup.arm (h-j)) test dec) tail

def residual (k m : Nat) := if k = 0 then 1 else m+2

/-- At exponent zero the unit power survives in slot one. Otherwise
the base survives in slot zero. The opposite power slot is always clear. -/
theorem inherited (p : ClockPower.Ready c k w t) :
    Counters c k w t (residual k w.length) 0 := by
  obtain ⟨xs,ys,s,power,base⟩ := p.registers
  have addr : addressSlot k = ClockPower.slot (!(ClockPower.odd k)) := by
    unfold addressSlot ClockRound.target
    by_cases hk : k = 0
    · subst k; rfl
    · rw [if_neg hk]
      cases ClockPower.odd k <;> rfl
  refine ⟨s.add.valid,?_,?_,s.add.tmp⟩
  · by_cases hk : k = 0
    · subst k
      exact ⟨xs,s.len,s.counter,power⟩
    · have time : timeSlot k = 0 := by
        unfold timeSlot ClockRound.target
        rw [if_neg hk]
        cases ClockPower.odd k <;> rfl
      rw [time,residual,if_neg hk]
      exact ⟨ys,s.add.sourceWidth,s.add.source,base⟩
  · rw [addr]
    exact ⟨_,s.add.targetWidth,s.add.target,Transfer.zeros _⟩

/-- Register invariant for a claim row at time and address (i,j). -/
structure Ready (c k : Nat) (w : List Bool) (t : Tape) (i j : Nat) : Prop where
  counters : Counters c k w t i j
  length_cells : ClockPower.LengthIntact w t
  clock : ∃ ds, ds.length = widthAt c w ∧
    Stores t (offset c (ClockRound.target k) w) ds ∧ value ds = deadline k w.length

theorem after_deadline (p : ClockPower.Ready c k w t)
    (d : ClockRound.Holds c (ClockRound.target k) w t u (deadline k w.length)) :
    Ready c k w u (residual k w.length) 0 := by
  have old := inherited p
  have frame : Transfer.Unchanged c (ClockRound.target k) (ClockRound.target k) w t u :=
    fun x away _ => d.frame x away
  obtain ⟨_,time,address,lt⟩ := positions k
  obtain ⟨ys,sz,timer,val⟩ := old.timeData
  obtain ⟨zs,len,addr,zero⟩ := old.addressData
  have ne : 3 ≠ ClockRound.target k := by omega
  refine ⟨⟨d.valid,⟨ys,sz,frame.other time time sz timer,val⟩,
    ⟨zs,len,frame.other address address len addr,zero⟩,
    frame.other ne ne List.length_replicate old.scratch⟩,?_,d.data⟩
  intro x hx
  exact (d.frame x (.inl (by unfold offset; omega))).trans (p.length_cells x hx)

def clearTime (k : Nat) := untilTrue (InputLookup.step (4-timeSlot k))

/-- This also resets time for an arbitrary later address. -/
theorem clear {i a : Nat} (s : Ready c k w t i a) :
    let u := RegisterLoop.cleared c (timeSlot k) w t
    Exec (0 : Position w) (offset c (timeSlot k) w) (offset c 4 w) (clearTime k) t u true ∧
    Ready c k w u 0 a := by
  obtain ⟨pos,ne,_,_⟩ := positions k
  obtain ⟨xs,len,stored,_⟩ := s.counters.timeData
  obtain ⟨ys,size,addr,val⟩ := s.counters.addressData
  obtain ⟨ds,sz,clock,eq⟩ := s.clock
  have run := countdown 0 pos.tmpLeft pos.home s.counters.valid len stored
  refine ⟨run.execution,⟨⟨cleared_valid s.counters.valid (Nat.lt_trans pos.tmpLeft pos.home),
    ⟨_,List.length_replicate,cleared_target _ _ _ _,Transfer.zeros _⟩,
    ⟨ys,size,cleared_other pos.tmpSource.symm size addr,val⟩,
    cleared_other pos.tmpTarget.symm List.length_replicate s.counters.scratch⟩,?_,
    ⟨ds,sz,cleared_other ne.symm sz clock,eq⟩⟩⟩
  intro x hx
  unfold RegisterLoop.cleared
  rw [frame _ _ _ _ (.inl (by unfold offset; omega))]
  exact s.length_cells x hx

def machine (c k : Nat) := (ClockRound.machine c k).chain (clearTime k).runOn

/-- A single width multiplier works for every input. Both counters
and the disposable lookup slot are zero at the first halt. -/
theorem first_claim (n a k : Nat) :
    ∃ c : Nat, ∀ w : List Bool,
      let M := machine c k
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
        (M.run w v).head = offset c 4 w ∧ Ready c k w (M.run w v).tape 0 0 ∧
        M.output w v = [] ∧ M.space w v ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := ClockRound.stream_deadline n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,b,t,hb,input,head,p,d,out,space⟩ := all w
  obtain ⟨run,ready⟩ := clear (after_deadline p d)
  obtain ⟨v,hv,eq,o,budget⟩ := run.chain_run hb input head rfl
  refine ⟨cap,v,hv,?_,?_,?_,o.trans out,Nat.le_trans (Nat.le_of_eq budget) space⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · rfl
  · exact ready

/-- End-to-end test of a Boolean predicate on the initial cell.
The predicate is fixed in the control before the input is supplied. -/
theorem first_probe (n a k : Nat) (test : Option Bool → Bool) :
    ∃ c : Nat, ∀ w : List Bool,
      let M := machine c k
      let R := ClaimAddress.program k (fun b => pureFlag (test b))
      let N := M.chain R.runOn
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      ∃ v t, N.FirstHalt w v ∧
        N.run w v = cell 0 (rightLabel (ClockPower.states c k +
          (ClockRound.program k).n + (clearTime k).n) (R.exit (test w[0]?))) (offset c 4 w) t ∧
        Ready c k w t 0 0 ∧ N.output w v = [] ∧
        N.space w v ≤ (4+5*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,all⟩ := first_claim n a k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,b,hb,input,head,ready,out,bound⟩ := all w
  let i : Circular.Index (deadline k w.length) := ⟨0,by unfold Circular.width; omega⟩
  let x : Cell n a := ⟨.blank,none⟩
  have mono : offset c 0 w ≤ offset c 4 w := by unfold offset; omega
  obtain ⟨v,hv,eq,o,budget⟩ := chain_claim (k := k) ⟨0,by omega⟩ i x
    (fun b => pureFlag (test b)) hb input head ready.counters
    (pure_exec (test w[0]?) mono)
  exact ⟨cap,v,_,hv,eq,ready,o.trans out,Nat.le_trans (Nat.le_of_eq budget) bound⟩

end ATL.Complexity.ClaimInit
