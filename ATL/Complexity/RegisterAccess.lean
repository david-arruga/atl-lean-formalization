import ATL.Complexity.RegisterMove

/-! A fixed-distance register call with one result bit carried back in control. -/
namespace ATL.Complexity.RegisterAccess
open Transducer Adjacent RegisterMove BinaryCounter

/-- Two copies of the rightward scan, one per possible result bit. -/
def lane (b : Bool) (x : Fin 3) : Fin 6 :=
  ⟨(if b then 3 else 0)+x.val,by split <;> omega⟩

def backScan : Transducer 6 1 where
  start := 0
  halt x := x == 2 || x == 5
  transition x a s :=
    if h : x.val < 3 then
      retarget (lane false) ((seek true).transition ⟨x.val,h⟩ a s)
    else retarget (lane true) ((seek true).transition ⟨x.val-3,by omega⟩ a s)

/-- A call has two distinguishable halting controls. -/
structure Routine where
  n : Nat
  runOn : Transducer n 1
  exit : Bool → Fin n
  readFlag : Fin n → Bool
  live : runOn.halt runOn.start = false
  final : ∀ b, runOn.halt (exit b) = true
  decode : ∀ b, readFlag (exit b) = b

namespace Routine

variable (R : Routine)

def route (q : Fin R.n) : Fin (6+R.n) :=
  if R.runOn.halt q then ⟨(lane (R.readFlag q) 0).val,by omega⟩
  else rightLabel 6 q

def liftLane (b : Bool) (q : Fin 3) : Fin (6+R.n) := ⟨(lane b q).val,by omega⟩

def returning : Transducer (6+R.n) 1 where
  start := R.route R.runOn.start
  halt q := if h : q.val < 6 then backScan.halt ⟨q.val,h⟩ else false
  transition q a s :=
    if h : q.val < 6 then
      retarget (fun x => ⟨x.val,by omega⟩) (backScan.transition ⟨q.val,h⟩ a s)
    else retarget R.route (R.runOn.transition ⟨q.val-6,by omega⟩ a s)

theorem inner_sim : R.returning.Simulates R.runOn R.route := by
  intro w z live
  have e : R.route z.control = rightLabel 6 z.control := by simp [route,live]
  simp only [tick,relabel,returning,e,rightLabel,dif_neg (show ¬ 6+z.control.val < 6 by omega),
    Nat.add_sub_cancel_left,live,Bool.false_eq_true,if_false,retarget]

theorem return_sim (b : Bool) : R.returning.Simulates (seek true) (R.liftLane b) := by
  intro w z live
  obtain ⟨⟨q,h⟩,i,j,t⟩ := z
  have e : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases e with rfl | rfl | rfl <;> cases b <;> rfl

def farther : Routine where
  n := 3+(6+R.n)
  runOn := (seek false).chain R.returning
  exit b := rightLabel 3 (R.liftLane b 2)
  readFlag q := decide (6 ≤ q.val)
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

theorem distinct (b : Bool) : R.runOn.start ≠ R.exit b := by
  intro h
  have e := R.live
  rw [h,R.final] at e
  contradiction

end Routine


variable {w : List Bool} (i : Position w) {t u : Tape} {p q lo : Nat}

/-- The inner operation may change digits. The return scan relies on
the neighbours in the resulting tape, not just the input tape. -/
theorem wrap (R : Routine) (b : Bool) (before : Neighbours t p q)
    (after : Neighbours u p q) (l : lo ≤ p)
    (inner : Silent R.runOn lo q (cell i R.runOn.start p t) (cell i (R.exit b) p u)) :
    Silent R.farther.runOn lo q (cell i R.farther.runOn.start q t)
      (cell i (R.farther.exit b) q u) := by
  have left := (to_left i before).transfer (chain_left (seek false) R.returning) (by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control e))
  have mid := inner.transfer R.inner_sim (by
    intro e
    exact R.distinct b (congrArg Internal.control e))
  have right := (to_right i after).transfer (R.return_sim b) (by
    intro e
    exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Internal.control e))
  have route : R.route (R.exit b) = R.liftLane b 0 := by
    simp [Routine.route,R.final,R.decode,Routine.liftLane]
  have middle : Silent R.returning lo q (cell i R.returning.start p t)
      (cell i (R.liftLane b 0) p u) := by
    rw [← route]
    exact mid
  have both := middle.trans (right.widen l (Nat.le_refl _))
  have last := both.transfer (chain_right (seek false) R.returning) (by
    intro e
    have eq := congrArg Internal.head e
    exact (Nat.ne_of_lt before.lt) eq)
  exact (left.widen l (Nat.le_refl _)).trans last

def localCall (inc : Bool) : Routine where
  n := 6
  runOn := BinaryCounter.machine inc
  exit := done
  readFlag q := q == 5
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

/-- The distance is compiled into finite control. -/
def call (inc : Bool) : Nat → Routine
  | 0 => localCall inc
  | d+1 => (call inc d).farther

variable {c r j : Nat} {bs : List Bool}

def updated (inc : Bool) (c j : Nat) (w : List Bool) (bs : List Bool) (t : Tape) :=
  layout (offset c j w) (digits inc bs) t

theorem valid_update (inc : Bool) (valid : Valid c r w t) (hj : j < r)
    (len : bs.length = widthAt c w) :
    Valid c r w (updated inc c j w bs t) :=
  valid.replace ⟨j,hj⟩ _ ((width inc bs).trans len)

theorem other_slot (inc : Bool) (len : bs.length = widthAt c w)
    {k : Nat} {xs : List Bool} (ne : k ≠ j) (size : xs.length = widthAt c w)
    (old : Stores t (offset c k w) xs) :
    Stores (updated inc c j w bs t) (offset c k w) xs := by
  apply old.other
  have mono (a b : Nat) (lt : a < b) : offset c a w + widthAt c w + 2 ≤ offset c b w := by
    rw [← stride]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  rw [width]
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have := mono k j lt
    omega
  · have := mono j k gt
    omega


/-- The upper endpoint must cover the selected register's delimiter
and the starting marker. For a remote call the latter suffices. -/
theorem access (inc : Bool) (d : Nat) (valid : Valid c r w t) (index : j+d < r)
    (len : bs.length = widthAt c w) (stored : Stores t (offset c j w) bs)
    (hi : Nat) (endSlot : offset c j w + widthAt c w + 1 ≤ hi)
    (start : offset c (j+d) w ≤ hi) :
    let R := call inc d
    Silent R.runOn (offset c j w) hi (cell i R.runOn.start (offset c (j+d) w) t)
      (cell i (R.exit (flag inc bs)) (offset c (j+d) w) (updated inc c j w bs t)) := by
  induction d generalizing hi with
  | zero =>
    have step := segment i inc (offset c j w) bs t
    unfold Stores at stored
    rw [stored,len] at step
    exact step.widen (Nat.le_refl _) endSlot
  | succ d ih =>
    have mono : offset c j w ≤ offset c (j+d) w :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : j ≤ j+d)) _
    have next : offset c (j+(d+1)) w = offset c (j+d) w + widthAt c w + 2 :=
      stride c (j+d) w
    have current := ih (by omega) (offset c (j+(d+1)) w) (by omega) (by omega)
    have new := valid_update inc valid (by omega : j < r) len
    have go := wrap i (call inc d) (flag inc bs)
      (valid.neighbours (j+d) index) (new.neighbours (j+d) index) mono current
    exact go.widen (Nat.le_refl _) start

theorem remote (inc : Bool) (d : Nat) (valid : Valid c r w t) (index : j+(d+1) < r)
    (len : bs.length = widthAt c w) (stored : Stores t (offset c j w) bs) :
    let R := call inc (d+1)
    let home := offset c (j+(d+1)) w
    Silent R.runOn (offset c j w) home (cell i R.runOn.start home t)
      (cell i (R.exit (flag inc bs)) home (updated inc c j w bs t)) := by
  have mono : offset c j w ≤ offset c (j+d) w :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : j ≤ j+d)) _
  apply access i inc (d+1) valid index len stored _ _ (Nat.le_refl _)
  have := stride c (j+d) w
  change offset c j w + widthAt c w + 1 ≤ offset c (j+d+1) w
  omega

/-- A host may redirect each result label to a separate continuation. -/
theorem remote_run (inc : Bool) (d : Nat) (valid : Valid c r w t)
    (index : j+(d+1) < r) (len : bs.length = widthAt c w)
    (stored : Stores t (offset c j w) bs)
    {n : Nat} {M : Transducer n 1} {f : Fin (call inc (d+1)).n → Fin n}
    (sim : M.Simulates (call inc (d+1)).runOn f) {s : Nat}
    (entry : M.run w s =
      cell i (f (call inc (d+1)).runOn.start) (offset c (j+(d+1)) w) t) :
    ∃ u > s, M.run w u = cell i (f ((call inc (d+1)).exit (flag inc bs)))
        (offset c (j+(d+1)) w) (updated inc c j w bs t) ∧
      M.output w u = M.output w s ∧ M.space w u = M.space w s := by
  have step := (remote i inc d valid index len stored).transfer sim (by
    intro e
    exact (call inc (d+1)).distinct _ (congrArg Internal.control e))
  obtain ⟨u,lt,e,o,b⟩ := step.realize (t := s) entry
  have h := M.head_lt w s
  rw [entry] at h
  change offset c (j+(d+1)) w < M.space w s at h
  have := M.space_mono (w := w) (Nat.le_of_lt lt)
  exact ⟨u,lt,e,o,by omega⟩


theorem bank_slot (c r : Nat) (w : List Bool) (j : Nat) (hj : j < r) :
    Stores (bank c w r) (offset c j w) (List.replicate (widthAt c w) false) := by
  refine stores_of_agreement _ _ _ (bank c w j) ?_
  intro x _ hi
  rw [List.length_replicate] at hi
  rw [stable c (j+1) r w x (by rw [stride]; omega) hj,bank]

/-- Allocate j+d+2 slots, operate on slot j from the last marker and
halt with the result in the final control. The original space bound holds. -/
theorem allocated_call (inc : Bool) (c j d : Nat) (w : List Bool) :
    let last := j+(d+1)
    let R := call inc (d+1)
    let M := (build c last).chain R.runOn
    let zeros := List.replicate (widthAt c w) false
    ∃ u, M.FirstHalt w u ∧
      M.run w u = cell (LengthRegister.cursor w w.length (Nat.le_refl _))
        (rightLabel (states c last) (R.exit (flag inc zeros))) (offset c last w)
        (updated inc c j w zeros (bank c w (last+1))) ∧
      M.output w u = [] ∧ M.space w u ≤ offset c (last+1) w := by
  intro last R M zeros
  obtain ⟨s,hs,ei,ej,et,out,bound⟩ := ready_bank c last w
  obtain ⟨eq,oe,sz⟩ := Simulates.prefix (chain_left (build c last) R.runOn) rfl hs s (Nat.le_refl _)
  let input := LengthRegister.cursor w w.length (Nat.le_refl _)
  have entry : M.run w s =
      cell input (rightLabel (states c last) R.runOn.start) (offset c last w)
        (bank c w (last+1)) := by
    unfold M
    rw [eq]
    have stopM := hs.1
    unfold Halted at stopM
    unfold relabel leftLabel
    rw [if_pos stopM,ei,ej,et]
    rfl
  have stored := bank_slot c (last+1) w j (by unfold last; omega)
  obtain ⟨v,_,e,o,b⟩ := remote_run input inc d (bank_valid c (last+1) w)
    (Nat.lt_succ_self last) List.length_replicate stored
    (chain_right (build c last) R.runOn) (s := s) entry
  have halt : M.Halted w v := by
    unfold Halted M
    rw [e]
    simp only [chain,cell,rightLabel,Nat.add_sub_cancel_left]
    split
    · omega
    · exact R.final (flag inc zeros)
  obtain ⟨u,le,hu⟩ := LengthNavigation.earliest v halt
  obtain ⟨fr,fo⟩ := M.frozen hu.1 le
  refine ⟨u,hu,fr.symm.trans e,fo.symm.trans (o.trans (oe.trans out)),?_⟩
  exact Nat.le_trans (M.space_mono le) (Nat.le_trans (Nat.le_of_eq (b.trans sz)) bound)

end ATL.Complexity.RegisterAccess
