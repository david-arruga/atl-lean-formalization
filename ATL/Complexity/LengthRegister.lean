import ATL.Complexity.CounterControl

/-! Compute the input length in binary, starting on a blank work tape. -/
namespace ATL.Complexity.LengthRegister

open BinaryCounter CounterControl Transducer

def next (bs : List Bool) : List Bool :=
  if flag true bs then digits true bs ++ [true] else digits true bs

def bits : Nat → List Bool
  | 0 => []
  | k+1 => next (bits k)

theorem high_one (bs : List Bool) : value (bs ++ [true]) = value bs + 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append,value,ih,List.length_cons,Nat.pow_succ]
    omega

theorem next_value (bs : List Bool) : value (next bs) = value bs + 1 := by
  unfold next
  split
  · rename_i h
    rw [high_one,width,wrap bs h,(overflow_iff bs).mp h,Nat.zero_add]
  · rename_i h
    exact succ_of_no_overflow bs (by simpa using h)

theorem bits_value (k : Nat) : value (bits k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bits,next_value,ih]

theorem width_mono (k : Nat) : (bits k).length ≤ (bits (k+1)).length := by
  simp only [bits]
  unfold next
  split <;> simp [width]

theorem width_bound (k : Nat) : (bits k).length ≤ (k+2).log2 + 1 := by
  suffices h : 2^(bits k).length ≤ 2*(k+1) by
    have lt : 2^(bits k).length < 2^((k+2).log2 + 1 + 1) := by
      have hh : k+2 < 2^((k+2).log2+1) := Nat.lt_log2_self
      rw [Nat.pow_succ _ ((k+2).log2+1)]
      omega
    exact Nat.le_of_not_gt fun gt => (Nat.not_le_of_lt lt)
      (Nat.pow_le_pow_right (by decide) gt)
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [bits]
    unfold next
    split
    · rename_i h
      have e := (overflow_iff _).mp h
      rw [bits_value] at e
      simp only [List.length_append,width,List.length_cons,List.length_nil,Nat.pow_succ]
      omega
    · rw [width]; omega

/-- State 8 installs the marker, 9 reads the next input symbol,
10 seeks the old delimiter, 11 returns and 12 halts. -/
def program : Program 5 where
  start := 8
  exit _ carry := if carry then 10 else 9
  halt q := q == 4
  instruction q b s :=
    if q = 0 then ⟨9,.right,.work 0,.stay,none⟩
    else if q = 1 then
      match b with
      | .bit _ => ⟨entry true,.right,s,.stay,none⟩
      | _ => ⟨12,.stay,s,.stay,none⟩
    else if q = 2 then
      match s with
      | .blank => ⟨11,.stay,.input true,.left,none⟩
      | _ => ⟨10,.stay,s,.right,none⟩
    else
      match s with
      | .work _ => ⟨9,.stay,s,.stay,none⟩
      | _ => ⟨11,.stay,s,.left,none⟩

abbrev counter := host program
def blank : Tape := fun _ => .blank
variable {w : List Bool} (i : Position w)

def state (q : Fin 13) (j : Nat) (t : Tape) : Internal 13 1 w := ⟨q,i,j,t⟩

private theorem keep (t : Tape) (j : Nat) (s : Symbol 1) (e : t j = s) :
    put t j s = t := by
  funext k
  by_cases h : k = j <;> simp [put,h,e]

private theorem tick_at (q : Fin 13) (j : Nat) (t : Tape) (b : InputSymbol)
    (s : Symbol 1) (h : counter.halt q = false) (e : t j = s) (r : read w i = b) :
    counter.tick (state i q j t) =
      let c := counter.transition q b s
      (state (shift i c.inputMove) c.target (move j c.workMove) (put t j c.write),c.emit) := by
  simp only [tick,state,h,Bool.false_eq_true,if_false,e,r]
  rfl

private theorem first (j : Nat) (b : Bool) (bs : List Bool) (t : Tape) :
    body j (b::bs) t j = .input b := by
  rw [body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]


/-- Seek the first blank, write a high one and rewind over the old digits.
The next blank is supplied by the unused suffix and need not be visited. -/
theorem extend_body (bs : List Bool) (t : Tape) (j hi : Nat)
    (r : j + bs.length ≤ hi) (free : t (j + bs.length + 1) = .blank) :
    Silent counter 0 hi (state i 10 j (body j bs t))
      (state i 11 (j-1) (body j (bs ++ [true]) t)) := by
  induction bs generalizing j t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at free r
    refine .step (Nat.zero_le _) r (Nat.zero_le _) (show j-1 ≤ hi by omega) ?_
    have e : body j [] t j = .blank := by simp [body,put]
    rw [tick_at i _ _ _ _ _ (by decide) e rfl]
    change (state i 11 (j-1) (put (body j [] t) j (.input true)),none) = _
    have eq : put (body j [] t) j (.input true) = body j [true] t := by
      funext k
      by_cases a : k = j
      · subst k; simp [body,put]
      by_cases b : k = j+1
      · subst k; simp [body,put,free]
      simp [body,put,a,b]
    rw [eq]
    rfl
  | cons b bs ih =>
    simp only [List.length_cons] at free r
    have right : Silent counter 0 hi (state i 10 j (body j (b::bs) t))
        (state i 10 (j+1) (body j (b::bs) t)) := by
      refine .step (Nat.zero_le _) (show j ≤ hi by omega)
        (Nat.zero_le _) (show j+1 ≤ hi by omega) ?_
      rw [tick_at i _ _ _ _ _ (by decide) (first j b bs t) rfl]
      change (state i 10 (j+1) (put (body j (b::bs) t) j (.input b)),none) = _
      rw [keep _ _ _ (first j b bs t)]
    have mid := ih (put t j (.input b)) (j+1) (by omega) (by
      rw [show j+1+bs.length+1 = j+(bs.length+1)+1 by omega]
      simp [put,free,show j+(bs.length+1)+1 ≠ j by omega])
    rw [Nat.add_sub_cancel] at mid
    apply (right.trans mid).trans
    refine .step (Nat.zero_le _) (show j ≤ hi by omega)
      (Nat.zero_le _) (show j-1 ≤ hi by omega) ?_
    have e := first j b (bs ++ [true]) t
    rw [body] at e
    rw [tick_at i _ _ _ _ _ (by decide) e rfl]
    change (state i 11 (j-1) (put (body (j+1) (bs ++ [true]) (put t j (.input b)))
      j (.input b)),none) = _
    rw [keep _ _ _ e]
    rfl

private theorem mark (bs : List Bool) : layout 0 bs blank 0 = .work 0 := by
  unfold layout
  rw [outside _ _ _ _ (.inl (by decide))]
  simp [put]

theorem extend (bs : List Bool) :
    Silent counter 0 (bs.length+1) (atMarker i 0 bs blank 10)
      (atMarker i 0 (bs ++ [true]) blank 9) := by
  have enter : Silent counter 0 (bs.length+1) (state i 10 0 (layout 0 bs blank))
      (state i 10 1 (layout 0 bs blank)) := by
    refine .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (show 1 ≤ bs.length+1 by omega) ?_
    rw [tick_at i _ _ _ _ _ (by decide) (mark bs) rfl]
    change (state i 10 1 (put (layout 0 bs blank) 0 (.work 0)),none) = _
    rw [keep _ _ _ (mark bs)]
  have mid := extend_body i bs (put blank 0 (.work 0)) 1 (bs.length+1)
    (by omega) (by simp [put,blank])
  apply (enter.trans mid).trans
  refine .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_
  change counter.tick (state i 11 0 (layout 0 (bs ++ [true]) blank)) = _
  rw [tick_at i _ _ _ _ _ (by decide) (mark _) rfl]
  change (state i 9 0 (put (layout 0 (bs ++ [true]) blank) 0 (.work 0)),none) = _
  rw [keep _ _ _ (mark _)]
  rfl


theorem advance_register (bs : List Bool) :
    Silent counter 0 (bs.length+1) (atMarker i 0 bs blank (entry true))
      (atMarker i 0 (next bs) blank 9) := by
  have h := CounterControl.inc program i 0 bs blank
  rw [Nat.zero_add] at h
  unfold next
  cases e : flag true bs <;> rw [e] at h
  · exact h
  · have ext := extend i (digits true bs)
    rw [width] at ext
    exact h.trans ext

def cursor (w : List Bool) (k : Nat) (h : k ≤ w.length) : Position w := ⟨k+1,by omega⟩

theorem consume (w : List Bool) (k : Nat) (h : k < w.length) :
    Silent counter 0 ((bits k).length+1)
      (atMarker (cursor w k (by omega)) 0 (bits k) blank 9)
      (atMarker (cursor w (k+1) h) 0 (bits (k+1)) blank 9) := by
  have a : Silent counter 0 ((bits k).length+1)
      (state (cursor w k (by omega)) 9 0 (layout 0 (bits k) blank))
      (atMarker (cursor w (k+1) h) 0 (bits k) blank (entry true)) := by
    refine .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_
    have r : read w (cursor w k (by omega)) = .bit w[k] := read_bit w k h
    rw [tick_at _ _ _ _ _ _ (by decide) (mark _) r]
    change (state (shift (cursor w k (by omega)) .right) 4 0
      (put (layout 0 (bits k) blank) 0 (.work 0)),none) = _
    rw [keep _ _ _ (mark _)]
    have sh : shift (cursor w k (by omega)) .right = cursor w (k+1) h := by
      apply Fin.ext
      simp [cursor,shift,Nat.min_eq_left (show k+1+1 ≤ w.length+1 by omega)]
    rw [sh]
    rfl
  exact a.trans (advance_register _ _)

theorem install_marker (w : List Bool) :
    Silent counter 0 0 (counter.initial w)
      (atMarker (cursor w 0 (Nat.zero_le _)) 0 [] blank 9) := by
  refine .step (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) ?_
  have eq : put blank 0 (.work 0) = layout 0 [] blank := by
    unfold layout
    rw [body,keep (put blank 0 (.work 0)) 1 .blank (by rfl)]
  have sh : shift (w := w) 0 .right = cursor w 0 (Nat.zero_le _) := by
    apply Fin.ext
    simp [cursor,shift]
  change (state (shift (w := w) 0 .right) 9 0 (put blank 0 (.work 0)),none) = _
  rw [eq,sh]
  rfl

/-- After k input bits, the register holds k and the head is on its marker. -/
theorem prefix_run (w : List Bool) (k : Nat) (h : k ≤ w.length) :
    ∃ s, counter.run w s = atMarker (cursor w k h) 0 (bits k) blank 9 ∧
      counter.output w s = [] ∧ counter.space w s ≤ (bits k).length + 2 := by
  induction k with
  | zero =>
    obtain ⟨s,_,e,o,b⟩ := (install_marker w).realize (t := 0) rfl
    exact ⟨s,e,o,Nat.le_trans b (by rw [space]; decide)⟩
  | succ k ih =>
    obtain ⟨s,e,o,b⟩ := ih (by omega)
    obtain ⟨u,_,e',o',b'⟩ := (consume w k h).realize e
    have := width_mono k
    exact ⟨u,e',o'.trans o,by omega⟩


/-- The right marker triggers a single stationary halt after the last bit. -/
theorem result (w : List Bool) :
    ∃ t, counter.FirstHalt w t ∧
      counter.run w t = atMarker (cursor w w.length (Nat.le_refl _)) 0 (bits w.length) blank 12 ∧
      counter.output w t = [] ∧ counter.space w t ≤ (bits w.length).length + 2 := by
  obtain ⟨s,e,o,b⟩ := prefix_run w w.length (Nat.le_refl _)
  let i := cursor w w.length (Nat.le_refl _)
  have last : counter.tick (counter.run w s) =
      (atMarker i 0 (bits w.length) blank 12,none) := by
    rw [e]
    change counter.tick (state i 9 0 (layout 0 (bits w.length) blank)) = _
    have r : read w i = .right := read_right w
    rw [tick_at _ _ _ _ _ _ (by decide) (mark _) r]
    change (state i 12 0 (put (layout 0 (bits w.length) blank) 0 (.work 0)),none) = _
    rw [keep _ _ _ (mark _)]
    rfl
  have final : counter.run w (s+1) = atMarker i 0 (bits w.length) blank 12 := by
    rw [run,last]
  refine ⟨s+1,⟨?_,?_⟩,final,?_,?_⟩
  · unfold Halted
    rw [final]
    rfl
  · intro j lt halted
    have stuck := (counter.frozen halted (show j ≤ s by omega)).1
    unfold Halted at halted
    rw [← stuck,e] at halted
    exact Bool.false_ne_true halted
  · rw [output,last,o]; rfl
  · rw [space,final]
    exact Nat.max_le.mpr ⟨b, (show 1 ≤ (bits w.length).length+2 by omega)⟩

/-- Space includes all earlier allocation, scans and carry propagation. -/
theorem length_logspace (w : List Bool) :
    ∃ t bs, counter.FirstHalt w t ∧
      counter.run w t = atMarker (cursor w w.length (Nat.le_refl _)) 0 bs blank 12 ∧
      value bs = w.length ∧ counter.output w t = [] ∧
      counter.space w t ≤ 4 * (w.length+2).log2 := by
  obtain ⟨t,h,e,o,b⟩ := result w
  refine ⟨t,bits w.length,h,e,bits_value _,o,?_⟩
  have := width_bound w.length
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  omega

end ATL.Complexity.LengthRegister
