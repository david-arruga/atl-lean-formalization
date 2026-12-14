import ATL.Complexity.ClaimInit

/-! Exact counter advances in the numbered claim block. -/
namespace ATL.Complexity.ClaimAdvance
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimAddress ClaimInit ClaimGame ClaimGame.Stream

/-- After root, win and lose, the cell varies fastest. -/
theorem claim_number {n a H : Nat} (time : Fin (H+1)) (addr : Circular.Index H)
    (x : Cell n a) :
    ((ClaimGame.states n a H).encode (.claim time addr x)).val =
      3 + (Circular.width H * cellCount n a * time.val +
        (cellCount n a * addr.val + ((cells n a).encode x).val)) := by
  rfl

inductive Axis where
  | address
  | time

def slot (k : Nat) : Axis → Nat
  | .address => addressSlot k
  | .time => timeSlot k

def selected (i j : Nat) : Axis → Nat
  | .address => j
  | .time => i

def limit (H : Nat) : Axis → Nat
  | .address => Circular.width H
  | .time => H+1

def setTime (axis : Axis) (i b : Nat) := selected b i axis
def setAddress (axis : Axis) (j b : Nat) := selected j b axis

def program (k : Nat) (axis : Axis) := call true (4-slot k axis)

variable {c k n a i j : Nat} {w : List Bool} {t u : Tape}

theorem placement (k : Nat) (axis : Axis) :
    slot k axis < 4 ∧ slot k axis ≠ ClockRound.target k ∧ slot k axis ≠ 3 := by
  obtain ⟨p,ht,ha,_⟩ := positions k
  cases axis
  · exact ⟨p.source,ha,p.distinct⟩
  · exact ⟨p.tmpLeft,ht,p.tmpTarget⟩

theorem digits_at (axis : Axis) (s : Ready c k w t i j) :
    ∃ xs, xs.length = widthAt c w ∧ Stores t (offset c (slot k axis) w) xs ∧
      value xs = selected i j axis := by
  cases axis
  · exact s.counters.addressData
  · exact s.counters.timeData

/-- Rebuild the invariant from a change confined to one counter. -/
theorem replace (axis : Axis) (s : Ready c k w t i j)
    (valid : Valid c 5 w u) (frame : Transfer.Unchanged c (slot k axis) (slot k axis) w t u)
    {xs : List Bool} (len : xs.length = widthAt c w)
    (stored : Stores u (offset c (slot k axis) w) xs) {b : Nat} (val : value xs = b) :
    Ready c k w u (setTime axis i b) (setAddress axis j b) := by
  obtain ⟨_,clock,scratch⟩ := placement k axis
  obtain ⟨ds,size,old,eq⟩ := s.clock
  refine ⟨⟨valid,?_,?_,frame.other scratch.symm scratch.symm List.length_replicate
    s.counters.scratch⟩,?_,ds,size,frame.other clock.symm clock.symm size old,eq⟩
  · cases axis
    · obtain ⟨ys,sz,h,v⟩ := s.counters.timeData
      have ne := (positions k).1.tmpSource
      exact ⟨ys,sz,frame.other ne ne sz h,v⟩
    · exact ⟨xs,len,stored,val⟩
  · cases axis
    · exact ⟨xs,len,stored,val⟩
    · obtain ⟨ys,sz,h,v⟩ := s.counters.addressData
      have ne := (positions k).1.tmpSource.symm
      exact ⟨ys,sz,frame.other ne ne sz h,v⟩
  · intro x hx
    have away : Transfer.Outside (offset c (slot k axis) w) (widthAt c w) x :=
      .inl (by unfold offset; omega)
    exact (frame x away away).trans (s.length_cells x hx)

/-- The final increment reaches a sentinel. It is not a valid row index. -/
theorem fits_next (axis : Axis) (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : selected i j axis < limit (deadline k w.length) axis) :
    selected i j axis + 1 < 2^widthAt c w := by
  obtain ⟨ht,ha⟩ := capacity _ _ _ cap
  cases axis
  · exact Nat.lt_of_le_of_lt lt ha
  · exact Nat.lt_of_le_of_lt lt ht

def Advanced (axis : Axis) (c k : Nat) (w : List Bool) (t u : Tape) (i j : Nat) :=
  let b := selected i j axis + 1
  Ready c k w u (setTime axis i b) (setAddress axis j b) ∧
    Transfer.Unchanged c (slot k axis) (slot k axis) w t u

theorem advance (axis : Axis) (cursor : Position w) (s : Ready c k w t i j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : selected i j axis < limit (deadline k w.length) axis) :
    ∃ u, Exec cursor (offset c 0 w) (offset c 4 w) (program k axis) t u false ∧
      Advanced axis c k w t u i j := by
  obtain ⟨xs,len,stored,val⟩ := digits_at axis s
  have fit := fits_next axis cap lt
  have ok : flag true xs = false := by
    cases h : flag true xs with
    | false => rfl
    | true =>
      have bad := (overflow_iff xs).mp h
      rw [len,val] at bad
      omega
  have left := (placement k axis).1
  have run := slot_call (i := cursor) true s.counters.valid left (by decide) len stored
    (show offset c 0 w ≤ offset c (slot k axis) w by unfold offset; omega)
  rw [ok] at run
  have frame : Transfer.Unchanged c (slot k axis) (slot k axis) w t
      (updated true c (slot k axis) w xs t) := by
    intro x away _
    exact Transfer.outside_write stored (width true xs) (by rwa [len])
  refine ⟨_,run,replace axis s (valid_update true s.counters.valid (by omega) len)
    frame ((width true xs).trans len) (stores_of_agreement _ _ _ _ (fun _ _ _ => rfl)) ?_,frame⟩
  rw [succ_of_no_overflow xs ok,val]

/-- Every linked advance preserves the existing prefix and peak space. -/
theorem chain_advance {z b : Nat} {M : Transducer z 1}
    (axis : Axis) (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (s : Ready c k w (M.run w b).tape i j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : selected i j axis < limit (deadline k w.length) axis) :
    let R := program k axis
    let N := M.chain R.runOn
    ∃ d u, N.FirstHalt w d ∧
      N.run w d = cell (M.run w b).input (rightLabel z (R.exit false)) (offset c 4 w) u ∧
      Advanced axis c k w (M.run w b).tape u i j ∧
      N.output w d = M.output w b ∧ N.space w d = M.space w b := by
  obtain ⟨u,run,ok⟩ := advance axis (M.run w b).input s cap lt
  obtain ⟨d,hd,eq,out,space⟩ := run.chain_run first rfl head rfl
  exact ⟨d,u,hd,eq,ok,out,space⟩

def clearAddress (k : Nat) := RegisterLoop.untilTrue (InputLookup.step (4-addressSlot k))

theorem reset_address (cursor : Position w) (s : Ready c k w t i j) :
    let u := RegisterLoop.cleared c (addressSlot k) w t
    Exec cursor (offset c 0 w) (offset c 4 w) (clearAddress k) t u true ∧
      Ready c k w u i 0 := by
  obtain ⟨xs,len,stored,_⟩ := s.counters.addressData
  have pos := (positions k).1
  have run := countdown cursor pos.source pos.home s.counters.valid len stored
  have frame : Transfer.Unchanged c (addressSlot k) (addressSlot k) w t
      (RegisterLoop.cleared c (addressSlot k) w t) := by
    intro x away _
    exact Transfer.outside_write stored (List.length_replicate.trans len.symm) (by rwa [len])
  exact ⟨Silent.widen run.execution (by unfold offset; omega) (Nat.le_refl _),
    replace .address s (RegisterLoop.cleared_valid s.counters.valid (Nat.lt_trans pos.source pos.home))
      frame List.length_replicate (RegisterLoop.cleared_target _ _ _ _) (Transfer.zeros _)⟩

/-- The caller establishes the address boundary. This routine resets
the address and advances time, including the final time sentinel. -/
def nextSlice (k : Nat) :=
  Control.branch (clearAddress k) (fun _ => program k .time)

theorem rollover (cursor : Position w)
    (s : Ready c k w t i (Circular.width (deadline k w.length)))
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : i ≤ deadline k w.length) :
    ∃ u, Exec cursor (offset c 0 w) (offset c 4 w) (nextSlice k) t u false ∧
      Ready c k w u (i+1) 0 := by
  obtain ⟨reset,zero⟩ := reset_address cursor s
  obtain ⟨u,run,ok⟩ := advance .time cursor zero cap (Nat.lt_succ_of_le lt)
  exact ⟨u,Exec.branching (fun _ => program k .time) reset run,ok.1⟩

/-- At the last address of a time slice, two actual calls reach the
next time and address zero. No test for the last address is assumed
inside either routine. -/
theorem end_slice {z b : Nat} {M : Transducer z 1}
    (first : M.FirstHalt w b) (head : (M.run w b).head = offset c 4 w)
    (s : Ready c k w (M.run w b).tape i j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (last : j+1 = Circular.width (deadline k w.length)) (lt : i ≤ deadline k w.length) :
    let N := (M.chain (program k .address).runOn).chain (nextSlice k).runOn
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c 4 w ∧ Ready c k w (N.run w d).tape (i+1) 0 ∧
      N.output w d = M.output w b ∧ N.space w d = M.space w b := by
  obtain ⟨d,u,hd,eq,ok,o,budget⟩ :=
    chain_advance .address first head s cap (show j < Circular.width (deadline k w.length) by omega)
  have atEnd : Ready c k w u i (j+1) := ok.1
  rw [last] at atEnd
  obtain ⟨v,run,ready⟩ := rollover (M.run w b).input atEnd cap lt
  obtain ⟨e,he,final,out,space⟩ := run.chain_run hd (by rw [eq]; rfl)
    (by rw [eq]; rfl) (by rw [eq]; rfl)
  refine ⟨e,he,?_,?_,?_,out.trans o,space.trans budget⟩
  all_goals rw [final]
  · rfl
  · rfl
  · exact ready

end ATL.Complexity.ClaimAdvance
