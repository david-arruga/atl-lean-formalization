import ATL.Complexity.HardGuardMachine
import ATL.Complexity.LiveProbe

/-! A fixed-width right shift. The return sweep writes the bit from
the next higher place and returns the original low bit in control. -/
namespace ATL.Complexity.HardHalf
open BinaryCounter Transducer RegisterAccess RegisterMove Adjacent

def lowBit : List Bool → Bool
  | [] => false
  | b::_ => b

def half : List Bool → List Bool
  | [] => []
  | _::bs => lowBit bs :: half bs

theorem length (xs : List Bool) : (half xs).length = xs.length := by
  induction xs <;> simp_all [half]

theorem value_eq (xs : List Bool) :
    value xs = (lowBit xs).toNat + 2 * value (half xs) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [half,value,value,lowBit]
    omega

theorem low (xs : List Bool) : lowBit xs = (value xs).testBit 0 := by
  have := value_eq xs
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_zero]
  cases h : lowBit xs <;> simp [h] at * <;> omega

theorem quotient (xs : List Bool) : value (half xs) = value xs / 2 := by
  have := value_eq xs
  have : (lowBit xs).toNat ≤ 1 := by cases lowBit xs <;> decide
  omega

def command (q : Fin 6) (s : Symbol 1) : Command 6 1 :=
  if q = 0 then ⟨1,.stay,s,.right,none⟩
  else if q = 1 then
    match s with
    | .input _ => ⟨1,.stay,s,.right,none⟩
    | _ => ⟨2,.stay,s,.left,none⟩
  else
    match s with
    | .input b =>
      let v := q == 3
      ⟨back b,.stay,.input v,.left,none⟩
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
      (cfg i (back (lowBit bs)) (j-1) (body j (half bs) t)) := by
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
    change control.tick (cfg i (back (lowBit bs)) j (body j (b::half bs) t)) = _
    rw [tick_at i _ _ _ _ (by cases lowBit bs <;> decide) (read (half bs))]
    have setBit : put (body j (b::half bs) t) j (.input (lowBit bs)) =
        body j (half (b::bs)) t :=
      BinaryCounter.overwrite _ _ _ _ _ _ (Nat.lt_succ_self j)
    rw [show lowBit (b::bs) = b from rfl]
    cases h : lowBit bs <;> cases b <;> rw [h] at setBit <;>
      exact congrArg (fun u => (cfg i _ (j-1) u,none)) setBit

theorem segment (p : Nat) (bs : List Bool) (t : Tape) :
    Silent control p (p + bs.length + 1)
      (cfg i 0 p (layout p bs t))
      (cfg i (done (lowBit bs)) p (layout p (half bs) t)) := by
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
  have e := marker p (half bs) t
  unfold layout at e
  rw [tick_at i _ _ _ _ (by cases lowBit bs <;> decide) e]
  cases lowBit bs <;>
    change (cfg i _ p (put (layout p (half bs) t) p (.work 0)),none) = _ <;>
    rw [same _ _ _ (marker p (half bs) t)] <;> rfl


def localHalf : Routine where
  n := 6
  runOn := control
  exit := done
  readFlag q := q == 5
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

def pop := localHalf.farther

theorem run {c : Nat} {t : Tape} {xs : List Bool}
    (valid : Valid c 8 w t) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c 6 w) xs) :
    RegisterBranch.Exec i (offset c 6 w) (offset c 7 w) pop t
      (layout (offset c 6 w) (half xs) t) (lowBit xs) := by
  have mid := segment i (offset c 6 w) xs t
  unfold Stores at stored
  rw [stored,len] at mid
  have new := valid.replace ⟨6,by decide⟩ (half xs) ((length xs).trans len)
  exact wrap i localHalf (lowBit xs) (valid.neighbours 6 (by decide))
    (new.neighbours 6 (by decide)) (Nat.le_refl _)
    (mid.widen (Nat.le_refl _) (by rw [stride c 6]; omega))

end ATL.Complexity.HardHalf
