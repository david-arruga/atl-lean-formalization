import ATL.Complexity.Multiply

/-! Load the base of the polynomial clock by counting marked input positions. -/
namespace ATL.Complexity.ClockBase
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch

namespace Scan
variable (R : Routine)

def localState (q : Fin 3) : Fin (3+R.n) := Fin.castAdd R.n q

/-- State 0 checks the cursor after each increment. State 1 succeeds
at the left marker. State 2 reports unexpected carry. -/
def route (q : Fin R.n) : Fin (3+R.n) :=
  if R.runOn.halt q then localState R (if R.readFlag q then 2 else 0)
  else rightLabel 3 q

def control : Transducer (3+R.n) 1 where
  start := rightLabel 3 R.runOn.start
  halt q := q.val == 1 || q.val == 2
  transition q a s :=
    if h : q.val < 3 then
      if a = .left then ⟨localState R 1,.stay,s,.stay,none⟩
      else ⟨rightLabel 3 R.runOn.start,.left,s,.stay,none⟩
    else retarget (route R) (R.runOn.transition ⟨q.val-3,by omega⟩ a s)

def routine : Routine where
  n := 3+R.n
  runOn := control R
  exit b := localState R (if b then 1 else 2)
  readFlag q := q.val == 1
  live := by simp [control,rightLabel]; omega
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

theorem simulation : (control R).Simulates R.runOn (route R) := by
  intro w z live
  have lab : route R z.control = rightLabel 3 z.control := by simp [route,live]
  have low : ¬ 3+z.control.val < 3 := by omega
  have dead : ((3+z.control.val == 1) || (3+z.control.val == 2)) = false := by
    simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne]
    omega
  simp only [tick,relabel,control,lab,rightLabel,dead,Bool.false_eq_true,if_false,
    dif_neg low,Nat.add_sub_cancel_left,live,retarget]

variable {w : List Bool} {i : Position w} {lo home : Nat} {t u : Tape}

theorem invoke (h : Exec i lo home R t u false) :
    Silent (control R) lo home (cell i (control R).start home t)
      (cell i (localState R 0) home u) := by
  have a := Silent.transfer h (simulation R) (by
    intro e
    exact R.distinct false (congrArg Internal.control e))
  have start : route R R.runOn.start = (control R).start := by
    simp [route,R.live,control]
  have finish : route R (R.exit false) = localState R 0 := by
    simp [route,R.final,R.decode]
  simp only [relabel,cell,start,finish] at a
  exact a

theorem check (i : Position w) (t : Tape) (home : Nat) :
    (control R).tick (cell i (localState R 0) home t) =
      if i.val = 0 then (cell i (localState R 1) home t,none)
      else (cell (shift i .left) (control R).start home t,none) := by
  have keep : (fun x => if x = home then t home else t x) = t := by
    funext x
    by_cases h : x = home <;> simp [h]
  have left : Transducer.read w i = .left ↔ i.val = 0 := by
    unfold Transducer.read
    split
    · simp_all
    · cases w[i.val-1]? <;> simp_all
  simp only [tick,cell,control,localState,Fin.val_castAdd,Fin.val_zero]
  simp [left,shift,move]
  split <;> simp_all

end Scan


def loader (distance : Nat) := Scan.routine (call true distance)

variable {c r j h : Nat} {w : List Bool} {t : Tape} {xs : List Bool}

/-- Count positions i through zero inclusive. A nonzero initial value is
allowed when the whole remaining scan fits. Only the selected digits change. -/
theorem scan (i : Position w) (left : j < h) (bound : h < r)
    (valid : Valid c r w t) (len : xs.length = widthAt c w)
    (stored : Stores t (offset c j w) xs)
    (fit : value xs + i.val + 1 < 2^widthAt c w) :
    ∃ ds, ds.length = widthAt c w ∧ value ds = value xs + i.val + 1 ∧
      CursorExec i 0 (offset c j w) (offset c h w) (loader (h-j))
        t (layout (offset c j w) ds t) true := by
  let R := call true (h-j)
  have mono : offset c j w ≤ offset c h w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt left)) _
  generalize eq : i.val = n at fit ⊢
  induction n generalizing i xs t
  all_goals
    have noCarry : flag true xs = false := by
      cases f : flag true xs with
      | false => rfl
      | true =>
        have e := (overflow_iff xs).mp f
        rw [len] at e
        omega
    have size := (width true xs).trans len
    have next := succ_of_no_overflow xs noCarry
    have inc := slot_call (i := i) true valid left bound len stored (Nat.le_refl _)
    rw [noCarry] at inc
    have head := Scan.invoke R inc
    let u := updated true c j w xs t
  case zero =>
    have last : Silent (Scan.control R) (offset c j w) (offset c h w)
        (cell i (Scan.localState R 0) (offset c h w) u)
        (cell 0 (Scan.localState R 1) (offset c h w) u) := by
      refine .step mono (Nat.le_refl _) mono (Nat.le_refl _) ?_
      rw [Scan.check,if_pos eq,show i = 0 from Fin.ext eq]
    exact ⟨_,size,next,head.trans last⟩
  case succ n ih =>
    have ne : i.val ≠ 0 := by omega
    have move : Silent (Scan.control R) (offset c j w) (offset c h w)
        (cell i (Scan.localState R 0) (offset c h w) u)
        (cell (shift i .left) (Scan.control R).start (offset c h w) u) := by
      refine .step mono (Nat.le_refl _) mono (Nat.le_refl _) ?_
      rw [Scan.check,if_neg ne]
    have smaller : (shift i .left).val = n := by simp [shift,eq]
    have v := valid_update true valid (Nat.lt_trans left bound) len
    have s : Stores u (offset c j w) (digits true xs) :=
      stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
    obtain ⟨ds,sz,val,tail⟩ := ih (shift i .left) v size s smaller (by omega)
    unfold CursorExec updated at tail
    rw [RegisterLoop.overwrite _ _ _ _ (size.trans sz.symm)] at tail
    exact ⟨ds,sz,by omega,(head.trans move).trans tail⟩


/-- The selected slot stores the base. Every other cell, including the
length register, agrees with the allocated tape outside the selected digits. -/
structure Prepared (c j h : Nat) (w : List Bool) (t : Tape) : Prop where
  valid : Valid c (h+1) w t
  base : ∃ bs, bs.length = widthAt c w ∧ value bs = w.length+2 ∧ Stores t (offset c j w) bs
  unchanged : ∀ x, Transfer.Outside (offset c j w) (widthAt c w) x → t x = bank c w (h+1) x

theorem Prepared.other {a : Nat} (p : Prepared c j h w t) (ha : a ≤ h) (ne : a ≠ j) :
    Stores t (offset c a w) (List.replicate (widthAt c w) false) := by
  have frame : Transfer.Unchanged c j j w (bank c w (h+1)) t := fun x hx _ => p.unchanged x hx
  exact frame.other ne ne List.length_replicate (bank_slot c (h+1) w a (by omega))

theorem Prepared.length_cells (p : Prepared c j h w t)
    (x : Nat) (lt : x < LengthNavigation.boundary w) :
    t x = ScratchBlock.source (LengthRegister.bits w.length) x := by
  have early : x < offset c 0 w := by simpa [offset] using lt
  rw [p.unchanged x (.inl (by unfold offset; omega)),
    stable c 0 (h+1) w x early (Nat.zero_le _)]
  rfl

def machine (c j h : Nat) := (build c h).chain (loader (h-j)).runOn

theorem loaded (w : List Bool) (left : j < h) (fit : w.length+2 < 2^widthAt c w) :
    let M := machine c j h
    ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
      (M.run w v).head = offset c h w ∧ Prepared c j h w (M.run w v).tape ∧
      M.output w v = [] ∧ M.space w v ≤ offset c (h+1) w := by
  obtain ⟨k,first,input,head,tape,out,bound⟩ := ready_bank c h w
  let i := LengthRegister.cursor w w.length (Nat.le_refl _)
  have slot := bank_slot c (h+1) w j (by omega)
  have size := @List.length_replicate Bool (widthAt c w) false
  have cap : value (List.replicate (widthAt c w) false) + i.val + 1 < 2^widthAt c w := by
    rw [Transfer.zeros,Nat.zero_add]
    exact fit
  obtain ⟨ds,len,val,exec⟩ := scan i left (Nat.lt_succ_self h) (bank_valid c (h+1) w)
    size slot cap
  rw [Transfer.zeros,Nat.zero_add] at val
  have prepared : Prepared c j h w (layout (offset c j w) ds (bank c w (h+1))) := by
    refine ⟨(bank_valid c (h+1) w).replace ⟨j,by omega⟩ ds len,
      ⟨ds,len,val,stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)⟩,?_⟩
    intro x away
    exact Transfer.outside_write slot (len.trans size.symm) (by rwa [size])
  obtain ⟨v,hv,eq,o,b⟩ := exec.chain_run first input head tape
  refine ⟨v,hv,?_,?_,?_,o.trans out,Nat.le_trans (Nat.le_of_eq b) bound⟩
  all_goals unfold machine; rw [eq]
  · rfl
  · rfl
  · exact prepared


open ClaimGame.Stream

/-- The same numerical ceiling that covers the stream already covers
the marked length and every power needed for the fixed exponent. -/
theorem capacity (n a k m : Nat) :
    m+2 ≤ ceiling n a (deadline k m) ∧
    ∀ e ≤ k, (m+2)^e ≤ ceiling n a (deadline k m) := by
  have lower : max 1 (max m ((m+2)^k)) ≤ deadline k m :=
    (Circular.bits_spec m ((m+2)^k)).1
  unfold ceiling Circular.width
  constructor
  · omega
  · intro e le
    have := Nat.pow_le_pow_right (by omega : 0 < m+2) le
    omega

/-- One fixed multiplier works for every input, including the empty
word and exponent zero. This loads the base, not its higher powers. -/
theorem stream_base (n a k j h : Nat) (left : j < h) :
    ∃ c : Nat, ∀ w : List Bool,
      let M := machine c j h
      ceiling n a (deadline k w.length) < 2^widthAt c w ∧
      (∀ e ≤ k, (w.length+2)^e < 2^widthAt c w) ∧
      ∃ v, M.FirstHalt w v ∧ (M.run w v).input = 0 ∧
        (M.run w v).head = offset c h w ∧ Prepared c j h w (M.run w v).tape ∧
        M.output w v = [] ∧ M.space w v ≤ (4+(h+1)*(3*c+2))*(w.length+2).log2 := by
  obtain ⟨c,_,limits⟩ := stream_bank n a k h
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,space⟩ := limits w
  obtain ⟨base,powers⟩ := capacity n a k w.length
  obtain ⟨v,hv,pos,head,ready,out,b⟩ := loaded w left (Nat.lt_of_le_of_lt base cap)
  exact ⟨cap,fun e le => Nat.lt_of_le_of_lt (powers e le) cap,
    v,hv,pos,head,ready,out,Nat.le_trans b space⟩

end ATL.Complexity.ClockBase
