import ATL.Complexity.LengthNavigation

/-! Extend a marked binary register by a fixed block of high zeros.
Only the block size is built into the control. -/
namespace ATL.Complexity.ScratchBlock
open Transducer BinaryCounter

def count (c k : Nat) (h : k ≤ c) : Fin (c+4) := ⟨k+3,by omega⟩

/-- States 0, 1 and 2 seek the delimiter, rewind and halt respectively.
State k+3 writes k more zeros followed by a blank delimiter. -/
def writer (c : Nat) : Transducer (c+4) 1 where
  start := 0
  halt q := q == 2
  transition q _ s :=
    if q = 0 then
      match s with
      | .blank => ⟨count c c (Nat.le_refl _),.stay,s,.stay,none⟩
      | _ => ⟨0,.stay,s,.right,none⟩
    else if q = 1 then
      match s with
      | .work _ => ⟨2,.stay,s,.stay,none⟩
      | _ => ⟨1,.stay,s,.left,none⟩
    else if q.val = 3 then ⟨1,.stay,.blank,.left,none⟩
    else ⟨⟨q.val-1,by omega⟩,.stay,.input false,.right,none⟩

variable {w : List Bool} (i : Position w) (c : Nat)

def atCell (q : Fin (c+4)) (j : Nat) (t : Tape) : Internal (c+4) 1 w := ⟨q,i,j,t⟩

private theorem keep (t : Tape) (j : Nat) (s : Symbol 1) (e : t j = s) :
    put t j s = t := by
  funext k
  by_cases h : k = j <;> simp [put,h,e]

private theorem tick_at (q : Fin (c+4)) (j : Nat) (t : Tape) (s : Symbol 1)
    (live : (writer c).halt q = false) (e : t j = s) :
    (writer c).tick (atCell i c q j t) =
      let a := (writer c).transition q (read w i) s
      (atCell i c a.target (move j a.workMove) (put t j a.write),none) := by
  simp only [tick,atCell,live,Bool.false_eq_true,if_false,e]
  simp only [writer]
  split
  · cases s <;> rfl
  split
  · cases s <;> rfl
  split <;> rfl

private theorem first (j : Nat) (b : Bool) (bs : List Bool) (t : Tape) :
    body j (b::bs) t j = .input b := by
  rw [body,outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]

private theorem write_tick (j k : Nat) (t : Tape) (h : k ≤ c) :
    (writer c).tick (atCell i c (count c k h) j t) =
      if a : k = 0 then (atCell i c 1 (j-1) (put t j .blank),none)
      else (atCell i c (count c (k-1) (by omega)) (j+1) (put t j (.input false)),none) := by
  have neq (b : Fin (c+4)) (hb : b.val < 3) : count c k h ≠ b := by
    intro e
    have := congrArg Fin.val e
    simp only [count] at this
    omega
  have e0 := neq 0 (by simp)
  have e1 := neq 1 (by simp)
  have e2 := neq 2 (by simp)
  rw [tick_at i c _ _ _ _ (by simp [writer,e2]) rfl]
  simp only [writer,e0,e1,if_false]
  cases k with
  | zero => rfl
  | succ k =>
    rw [dif_neg (Nat.succ_ne_zero _)]
    simp only [count,show k+1+3 ≠ 3 by omega,if_false,move]
    rfl


private theorem rewind (j : Nat) (b : Bool) (bs : List Bool) (t : Tape)
    (lo hi : Nat) (l : lo < j) (r : j ≤ hi) :
    let u := body j (b::bs) t
    Silent (writer c) lo hi (atCell i c 1 j u) (atCell i c 1 (j-1) u) := by
  refine .step (Nat.le_of_lt l) r (show lo ≤ j-1 by omega) (Nat.le_trans (Nat.sub_le _ _) r) ?_
  rw [tick_at i c _ _ _ _ (by rfl) (first j b bs t)]
  change (atCell i c 1 (j-1) (put (body j (b::bs) t) j (.input b)),none) = _
  rw [keep _ _ _ (first j b bs t)]

private theorem fill (k : Nat) (h : k ≤ c) (j lo hi : Nat) (t : Tape)
    (l : lo < j) (r : j+k ≤ hi) :
    Silent (writer c) lo hi (atCell i c (count c k h) j t)
      (atCell i c 1 (j-1) (body j (List.replicate k false) t)) := by
  induction k generalizing j t with
  | zero =>
    exact .step (Nat.le_of_lt l) r (show lo ≤ j-1 by omega) (show j-1 ≤ hi by omega)
      (by rw [write_tick]; rfl)
  | succ k ih =>
    have step : Silent (writer c) lo hi (atCell i c (count c (k+1) h) j t)
        (atCell i c (count c k (by omega)) (j+1) (put t j (.input false))) :=
      .step (Nat.le_of_lt l) (show j ≤ hi by omega) (show lo ≤ j+1 by omega)
        (show j+1 ≤ hi by omega) (by rw [write_tick]; rfl)
    have mid := ih (by omega) (j+1) (put t j (.input false)) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at mid
    rw [List.replicate_succ]
    exact (step.trans mid).trans (rewind i c j false _ t lo hi l (by omega))

private theorem seek (bs : List Bool) (j lo hi : Nat) (t : Tape)
    (l : lo < j) (r : j+bs.length+c ≤ hi) (free : t (j+bs.length) = .blank) :
    Silent (writer c) lo hi (atCell i c 0 j (body j bs t))
      (atCell i c 1 (j-1) (body j (bs ++ List.replicate c false) t)) := by
  induction bs generalizing j t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at free r
    rw [body,keep _ _ _ free,List.nil_append]
    refine Silent.trans ?_ (fill i c c (Nat.le_refl _) j lo hi t l r)
    refine .step (Nat.le_of_lt l) (show j ≤ hi by omega) (Nat.le_of_lt l)
      (show j ≤ hi by omega) ?_
    rw [tick_at i c _ _ _ _ (by rfl) free]
    change (atCell i c (count c c (Nat.le_refl _)) j (put t j .blank),none) = _
    rw [keep _ _ _ free]
  | cons b bs ih =>
    simp only [List.length_cons] at free r
    have step : Silent (writer c) lo hi (atCell i c 0 j (body j (b::bs) t))
        (atCell i c 0 (j+1) (body j (b::bs) t)) := by
      refine .step (Nat.le_of_lt l) (show j ≤ hi by omega) (show lo ≤ j+1 by omega)
        (show j+1 ≤ hi by omega) ?_
      rw [tick_at i c _ _ _ _ (by rfl) (first j b bs t)]
      change (atCell i c 0 (j+1) (put (body j (b::bs) t) j (.input b)),none) = _
      rw [keep _ _ _ (first j b bs t)]
    have mid := ih (j+1) (put t j (.input b)) (by omega) (by omega) (by
      rw [show j+1+bs.length = j+(bs.length+1) by omega]
      simp [put,free])
    rw [Nat.add_sub_cancel] at mid
    exact (step.trans mid).trans (rewind i c j b _ t lo hi l (by omega))


private theorem marker (p : Nat) (bs : List Bool) (t : Tape) :
    layout p bs t p = .work 0 := by
  unfold layout
  rw [outside _ _ _ _ (.inl (Nat.lt_succ_self _))]
  simp [put]

/-- The extension occupies the old delimiter through the new delimiter.
The backing tape is blank from the old delimiter onward. -/
theorem append_block (p : Nat) (bs : List Bool) (t : Tape)
    (free : ∀ j ≥ p+bs.length+1, t j = .blank) :
    Silent (writer c) p (p+bs.length+c+1)
      (atCell i c 0 p (layout p bs t))
      (atCell i c 2 p (layout p (bs ++ List.replicate c false) t)) := by
  have r : p+1 ≤ p+bs.length+c+1 := by omega
  have start : Silent (writer c) p (p+bs.length+c+1)
      (atCell i c 0 p (layout p bs t)) (atCell i c 0 (p+1) (layout p bs t)) := by
    refine .step (Nat.le_refl _) (by exact Nat.le_trans (Nat.le_succ _) r)
      (Nat.le_succ _) r ?_
    rw [tick_at i c _ _ _ _ (by rfl) (marker p bs t)]
    change (atCell i c 0 (p+1) (put (layout p bs t) p (.work 0)),none) = _
    rw [keep _ _ _ (marker p bs t)]
  have mid := seek i c bs (p+1) p (p+bs.length+c+1) (put t p (.work 0))
    (Nat.lt_succ_self _) (by omega) (by
      rw [put,if_neg (by omega)]
      exact free _ (by omega))
  rw [Nat.add_sub_cancel] at mid
  apply (start.trans mid).trans
  refine .step (Nat.le_refl _) (show p ≤ p+bs.length+c+1 by omega)
    (Nat.le_refl _) (show p ≤ p+bs.length+c+1 by omega) ?_
  let u := layout p (bs ++ List.replicate c false) t
  change (writer c).tick (atCell i c 1 p u) = _
  have e : u p = .work 0 := marker _ _ _
  rw [tick_at i c _ _ _ _ (by rfl) e]
  change (atCell i c 2 p (put u p (.work 0)),none) = _
  rw [keep _ _ _ e]

theorem append_value (bs : List Bool) :
    value (bs ++ List.replicate c false) = value bs := by
  induction bs with
  | nil =>
    simp only [List.nil_append]
    induction c with
    | zero => rfl
    | succ c ih => simp [List.replicate_succ,value,ih]
  | cons b bs ih => simp [value,ih]


/-- Cross the length delimiter and install the new register marker. -/
def install : Transducer 3 1 where
  start := 0
  halt q := q == 2
  transition q _ s :=
    if q = 0 then ⟨if s = .blank then 1 else 0,.stay,s,.right,none⟩
    else ⟨2,.stay,.work 0,.stay,none⟩

def pos (q : Fin 3) (j : Nat) (t : Tape) : Internal 3 1 w := ⟨q,i,j,t⟩

private theorem right (j : Nat) (t : Tape) (s : Symbol 1) (e : t j = s) :
    install.tick (pos i 0 j t) =
      (pos i (if s = .blank then 1 else 0) (j+1) t,none) := by
  change (pos i (if t j = .blank then 1 else 0) (j+1) (put t j (t j)),none) = _
  rw [keep _ _ _ rfl,e]

private theorem cross (bs : List Bool) (t : Tape) (lo j r : Nat) (l : lo ≤ j)
    (h : j + bs.length + 1 = r) :
    Silent install lo r (pos i 0 j (body j bs t)) (pos i 1 r (body j bs t)) := by
  induction bs generalizing j t with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at h
    subst r
    exact .step l (Nat.le_succ _) (Nat.le.step l) (Nat.le_refl _)
      (by rw [right i _ _ .blank (by simp [body,put])]; rfl)
  | cons b bs ih =>
    simp only [List.length_cons] at h
    refine Silent.trans ?_ (ih (put t j (.input b)) (j+1) (Nat.le.step l) (by omega))
    exact .step l (show j ≤ r by omega) (Nat.le.step l)
      (show j+1 ≤ r by omega) (by rw [right i _ _ _ (first j b bs t)]; rfl)

def source (bs : List Bool) := layout 0 bs LengthRegister.blank
def area (bs : List Bool) (k : Nat) :=
  layout (bs.length+2) (List.replicate k false) (source bs)

theorem tail_blank (bs : List Bool) (j : Nat) (h : bs.length+2 ≤ j) :
    source bs j = .blank := by
  unfold source
  rw [frame _ _ _ _ (.inr (by omega))]
  rfl

theorem preserve (bs : List Bool) (k j : Nat) (h : j < bs.length+2) :
    area bs k j = source bs j := frame _ _ _ _ (.inl h)

/-- Two adjacent registers. The right register contains k zeros. -/
def pair (p : Nat) (t : Tape) (bs : List Bool) (k : Nat) :=
  layout (p+bs.length+2) (List.replicate k false) (layout p bs t)

theorem before_pair (p : Nat) (t : Tape) (bs : List Bool) (k j : Nat)
    (h : j < p+bs.length+2) : pair p t bs k j = layout p bs t j :=
  frame _ _ _ _ (.inl h)

theorem prepareAt (p : Nat) (t : Tape) (bs : List Bool)
    (free : ∀ j ≥ p+bs.length+2, t j = .blank) :
    Silent install p (p+bs.length+2) (pos i 0 p (layout p bs t))
      (pos i 2 (p+bs.length+2) (pair p t bs 0)) := by
  have enter : Silent install p (p+bs.length+2) (pos i 0 p (layout p bs t))
      (pos i 0 (p+1) (layout p bs t)) :=
    .step (Nat.le_refl _) (show p ≤ p+bs.length+2 by omega) (Nat.le_succ _)
      (show p+1 ≤ p+bs.length+2 by omega)
      (by rw [right i _ _ _ (marker p bs t)]; rfl)
  have mid := cross i bs (put t p (.work 0)) p (p+1) (p+bs.length+2) (Nat.le_succ _) (by omega)
  apply (enter.trans mid).trans
  have l : p ≤ p+bs.length+2 := by omega
  refine .step l (Nat.le_refl _) l (Nat.le_refl _) ?_
  have eq : pair p t bs 0 = put (layout p bs t) (p+bs.length+2) (.work 0) := by
    unfold pair
    simp only [layout,List.replicate_zero,body]
    apply keep
    rw [put,if_neg (by omega),outside _ _ _ _ (.inr (by omega)),put,if_neg (by omega)]
    exact free _ (by omega)
  rw [eq]
  rfl

theorem prepare (bs : List Bool) :
    Silent install 0 (bs.length+2) (pos i 0 0 (source bs))
      (pos i 2 (bs.length+2) (area bs 0)) := by
  simpa only [pair,Nat.zero_add,area,source] using
    prepareAt i 0 LengthRegister.blank bs (fun _ _ => rfl)

theorem grow (bs : List Bool) (k : Nat) :
    Silent (writer c) (bs.length+2) (bs.length+2+k+c+1)
      (atCell i c 0 (bs.length+2) (area bs k))
      (atCell i c 2 (bs.length+2) (area bs (k+c))) := by
  have h := append_block i c (bs.length+2) (List.replicate k false) (source bs)
    (fun j hj => tail_blank bs j (by omega))
  have rep (n : Nat) : List.replicate n false ++ List.replicate c false = List.replicate (n+c) false := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.cons_append,ih,List.replicate_succ]
  rw [List.length_replicate,rep] at h
  exact h


open LengthRegister LengthNavigation

/-- After length measurement and marker installation, dispatch to any
continuation over the same work alphabet. -/
def startWith {n : Nat} (N : Transducer n 1) := counter.chain (install.chain N)

def ready {n : Nat} (w : List Bool) (q : Fin n) (k : Nat) :
    Internal (13+(3+n)) 1 w :=
  ⟨rightLabel 13 (rightLabel 3 q),cursor w w.length (Nat.le_refl _),boundary w,
    area (bits w.length) k⟩

theorem dispatch {n : Nat} (N : Transducer n 1) (w : List Bool) :
    ∃ t, (startWith N).run w t = ready w N.start 0 ∧
      (startWith N).output w t = [] ∧ (startWith N).space w t ≤ boundary w + 1 := by
  obtain ⟨s,_,e,o,b⟩ := handoff (install.chain N) w
  have p := prepare (cursor w w.length (Nat.le_refl _)) (bits w.length)
  have a := p.transfer (chain_left install N) (by
    intro eq
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control eq))
  have z := a.transfer (chain_right counter (install.chain N)) (by
    intro eq
    have h := congrArg (fun x => x.control.val) eq
    change 0 = 3 + N.start.val at h
    omega)
  obtain ⟨t,_,last,out,bound⟩ := z.realize (t := s) e
  refine ⟨t,last,out.trans o,?_⟩
  unfold startWith boundary
  omega

abbrev padding (c : Nat) := startWith (writer c)

theorem padding_run (w : List Bool) :
    ∃ t, (padding c).Halted w t ∧
      (padding c).run w t = ready w (2 : Fin (c+4)) c ∧
      (padding c).output w t = [] ∧ (padding c).space w t ≤ boundary w + c + 2 := by
  obtain ⟨s,e,o,b⟩ := dispatch (writer c) w
  have g := grow (cursor w w.length (Nat.le_refl _)) c (bits w.length) 0
  rw [Nat.zero_add] at g
  have a := g.transfer (chain_right install (writer c)) (by
    intro eq
    have h := congrArg Internal.control eq
    change (0 : Fin (c+4)) = 2 at h
    have hv := congrArg Fin.val h
    change 0 = 2 at hv
    contradiction)
  have z := a.transfer (chain_right counter (install.chain (writer c))) (by
    intro eq
    have h := congrArg (fun x => x.control.val) eq
    simp [relabel,atCell,rightLabel] at h)
  obtain ⟨t,_,last,out,bound⟩ := z.realize (t := s) e
  refine ⟨t,?_,last,out.trans o,?_⟩
  · unfold Halted padding startWith
    rw [last]
    simp [relabel,atCell,chain,rightLabel,writer]
    rfl
  · unfold padding startWith boundary at *
    omega


/-- A fixed control multiplier suffices for the first block, including
the two delimiters of each register. -/
theorem padding_logspace (w : List Bool) :
    ∃ t, (padding c).Halted w t ∧
      (padding c).run w t = ready w (2 : Fin (c+4)) c ∧
      (padding c).output w t = [] ∧
      (padding c).space w t ≤ (c+6) * (w.length+2).log2 := by
  obtain ⟨t,h,e,o,b⟩ := padding_run c w
  refine ⟨t,h,e,o,?_⟩
  have pos : 1 ≤ (w.length+2).log2 := Nat.le_of_not_gt fun h => by
    have := (Nat.log2_lt (by omega : w.length+2 ≠ 0)).mp h
    omega
  have sz := width_bound w.length
  have x := Nat.mul_le_mul_left c pos
  rw [Nat.add_mul]
  unfold boundary at b
  omega

end ATL.Complexity.ScratchBlock
