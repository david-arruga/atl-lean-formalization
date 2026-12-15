import ATL.Complexity.LiveTarget

/-! A uniform address loop. Slot four advances once per complete group. -/
namespace ATL.Complexity.RootLoop
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress ClaimInit OutputLoop LiveTarget

variable {n a k c j : Nat} {w xs : Word} {t u : Tape}

abbrev Frame (c : Nat) (w : Word) (t u : Tape) := Transfer.Unchanged c 4 4 w t u

theorem ready_below (s : Ready c k w t 0 0) (valid : Valid c 6 w u)
    (same : ∀ x < offset c 4 w, u x = t x) : Ready c k w u 0 0 := by
  have keep {r : Nat} {ds : Word} (lt : r < 4) (len : ds.length = widthAt c w)
      (stored : Stores t (offset c r w) ds) : Stores u (offset c r w) ds := by
    have le : offset c r w + widthAt c w + 2 ≤ offset c 4 w := by
      rw [← stride]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
    apply stores_of_agreement _ _ _ t
    intro x _ hi
    rw [same x (by omega)]
    exact congrFun stored.symm x
  obtain ⟨p,_,_,lt⟩ := positions k
  obtain ⟨ds,len,clock,val⟩ := s.clock
  refine ⟨⟨fun r h => valid r (by omega),
    ⟨_,List.length_replicate,keep p.tmpLeft List.length_replicate
      (RootTarget.zero_slot s.counters.timeData),Transfer.zeros _⟩,
    ⟨_,List.length_replicate,keep p.source List.length_replicate
      (RootTarget.zero_slot s.counters.addressData),Transfer.zeros _⟩,
    keep p.target List.length_replicate s.counters.scratch⟩,?_,
    ⟨ds,len,keep (by omega) len clock,val⟩⟩
  intro x hx
  rw [same x (by unfold offset; omega)]
  exact s.length_cells x hx

theorem replace (s : Ready c k w t 0 0) (valid : Valid c 6 w t)
    (len : xs.length = widthAt c w) (val : value xs = j) :
    Bank c k w (layout (offset c 4 w) xs t) j := by
  have h := valid.replace ⟨4,by decide⟩ xs len
  exact ⟨ready_below s h (fun x hx => BinaryCounter.frame _ _ _ _ (.inl hx)),h,
    xs,len,stores_of_agreement _ _ _ t (fun _ _ _ => rfl),val⟩

def test (k : Nat) := AddressBoundary.scaled 4 (5-ClockRound.target k) 2 1

theorem test_run (s : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Exec (0 : Position w) (offset c 0 w) (offset c 5 w) (test k) t t
      (decide (j = Circular.width (deadline k w.length))) := by
  obtain ⟨ds,len,clock,val⟩ := s.ready.clock
  obtain ⟨bs,size,addr,eq⟩ := s.address
  have lt := (positions k).2.2.2
  have p : PreservingAdd.Positions 6 (ClockRound.target k) 3 4 5 :=
    ⟨⟨by omega,by omega,by decide,by decide⟩,by omega,by decide,by decide⟩
  have data : PreservingAdd.Triple c 6 (ClockRound.target k) 3 4 w t ds
      (Multiply.cleared c w) bs :=
    ⟨⟨s.valid,len,List.length_replicate,clock,s.ready.counters.scratch⟩,size,addr⟩
  have run := AddressBoundary.scaled_run 0 4 p data (by rw [val]; exact (capacity _ _ _ cap).2)
  rw [eq,val] at run
  exact run

def next (k : Nat) := Control.branch (call true 1) (fun _ => test k)

def bodyCall (D : Machine n a) (k : Nat) := Control.branch (group D k) (fun _ => next k)

def clear := RegisterLoop.untilTrue (InputLookup.step 1)

def program (D : Machine n a) (k : Nat) :=
  Control.branch (RegisterLoop.untilTrue (bodyCall D k)) (fun _ => clear)


/-- The excluded endpoint is computed and tested by B. Neither the endpoint
nor the specification of emitted words is stored in the finite control. -/
def each (R B : Routine) :=
  Control.branch R (fun _ => Control.branch (call true 1) (fun _ => B))

def walk (R B : Routine) :=
  Control.branch (RegisterLoop.untilTrue (each R B)) (fun _ => clear)

variable {R B : Routine} {L : Nat} {fields : Fin L → Word}

def Emits (c k : Nat) (w : Word) (R : Routine) (fields : Fin L → Word) :=
  ∀ (i : Fin L) (x : Tape), Bank c k w x i.val →
    Call (0 : Position w) (offset c 5 w) R x x true (fields i)

structure Boundary (c k : Nat) (w : Word) (B : Routine) (L : Nat) : Prop where
  pos : 0 < L
  room : L < 2^widthAt c w
  check : ∀ {x : Tape} {l : Nat}, Bank c k w x l →
    Call (0 : Position w) (offset c 5 w) B x x (decide (l = L)) []

theorem width_boundary (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Boundary c k w (test k) (Circular.width (deadline k w.length)) :=
  ⟨PairTraversal.width_pos _,(capacity _ _ _ cap).2,fun s => quiet (test_run s cap)⟩

theorem step_with (emit : Emits c k w R fields)
    (bound : Boundary c k w B L)
    (s : Bank c k w t j) (lt : j < L) :
    ∃ v, Call (0 : Position w) (offset c 5 w) (each R B) t v
      (decide (j+1 = L)) (fields ⟨j,lt⟩) ∧
      Bank c k w v (j+1) ∧ Frame c w t v := by
  have send := emit ⟨j,lt⟩ t s
  obtain ⟨ds,len,stored,val⟩ := s.address
  have ok : flag true ds = false := by
    cases e : flag true ds with
    | false => rfl
    | true =>
      have bad := (overflow_iff ds).mp e
      rw [len,val] at bad
      have := bound.room
      omega
  have inc := slot_call (i := (0 : Position w)) true s.valid (by decide : 4 < 5)
    (by decide) len stored (show offset c 0 w ≤ offset c 4 w by unfold offset; omega)
  rw [ok] at inc
  have mid := replace s.ready s.valid ((width true ds).trans len)
    ((succ_of_no_overflow ds ok).trans (congrArg Nat.succ val))
  have run := branch (fun _ => Control.branch (call true 1) (fun _ => B)) send
    (branch (fun _ => B) (quiet inc) (bound.check mid))
  simp only [List.append_nil] at run
  exact ⟨_,run,mid,fun _ away _ => Transfer.outside_write stored (width true ds) (by rwa [len])⟩

theorem step (D : Machine n a)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (s : Bank c k w t j) (lt : j < Circular.width (deadline k w.length)) :
    ∃ v, Call (0 : Position w) (offset c 5 w) (bodyCall D k) t v
      (decide (j+1 = Circular.width (deadline k w.length))) (groupBits D ⟨j,lt⟩) ∧
      Bank c k w v (j+1) ∧ Frame c w t v := by
  exact step_with (fields := groupBits D) (R := group D k)
    (fun i _ bank => group_run D cap i bank) (width_boundary cap) s lt

theorem suffix_run_with (emit : Emits c k w R fields)
    (bound : Boundary c k w B L)
    (s : Bank c k w t j) (lt : j < L) :
    let W := L
    ∃ v, Call (0 : Position w) (offset c 5 w) (RegisterLoop.untilTrue (each R B))
      t v true (((List.finRange W).drop j).flatMap (fields)) ∧
      Bank c k w v W ∧ Frame c w t v := by
  intro W
  induction rem : W-j using Nat.strongRecOn generalizing t j with
  | ind r ih =>
    obtain ⟨v,run,mid,F⟩ := step_with emit bound s lt
    have hj : j < (List.finRange W).length := by rw [List.length_finRange]; exact lt
    rw [List.drop_eq_getElem_cons hj,List.flatMap_cons,List.getElem_finRange]
    by_cases hit : j+1 = W
    · rw [decide_eq_true hit] at run
      rw [List.drop_eq_nil_of_le (by rw [List.length_finRange,hit]; exact Nat.le_refl _),List.flatMap_nil,
        List.append_nil]
      rw [hit] at mid
      exact ⟨v,last run,mid,F⟩
    · rw [decide_eq_false hit] at run
      change j < W at lt
      obtain ⟨z,tail,done,G⟩ := ih (W-(j+1)) (by omega) mid
        (show j+1 < W by omega) rfl
      exact ⟨z,more run tail,done,fun x a b => (G x a b).trans (F x a b)⟩

theorem suffix_run (D : Machine n a)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (s : Bank c k w t j) (lt : j < Circular.width (deadline k w.length)) :
    let W := Circular.width (deadline k w.length)
    ∃ v, Call (0 : Position w) (offset c 5 w) (RegisterLoop.untilTrue (bodyCall D k))
      t v true (((List.finRange W).drop j).flatMap (groupBits D)) ∧
      Bank c k w v W ∧ Frame c w t v := by
  exact suffix_run_with (fields := groupBits D) (R := group D k)
    (fun i _ bank => group_run D cap i bank) (width_boundary cap) s lt

theorem clearing (valid : Valid c 6 w t) :
    Call (0 : Position w) (offset c 5 w) clear t (RegisterLoop.cleared c 4 w t) true [] := by
  obtain ⟨ds,len,stored⟩ := valid 4 (by decide)
  exact quiet (ClaimInit.countdown 0 (by decide : 4 < 5) (by decide) valid len stored).execution

/-- The excluded address is tested and cleared, never emitted. -/
theorem run_with (emit : Emits c k w R fields)
    (bound : Boundary c k w B L)
    (s : Bank c k w t 0) :
    Call (0 : Position w) (offset c 5 w) (walk R B) t t true
      ((List.finRange (L)).flatMap fields) := by
  obtain ⟨v,loop,done,F⟩ := suffix_run_with emit bound s bound.pos
  have reset := clearing done.valid
  have eq : RegisterLoop.cleared c 4 w v = t := by
    funext x
    have old := RootTarget.zero_slot s.address
    by_cases out : Transfer.Outside (offset c 4 w) (widthAt c w) x
    · obtain ⟨xs,len,stored,_⟩ := done.address
      exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F x out out)
    · exact PreservingAdd.agree_digits old (RegisterLoop.cleared_target _ _ _ _)
        (by rwa [Multiply.cleared,List.length_replicate])
  rw [eq] at reset
  have full := branch (fun _ => clear) loop reset
  rw [List.append_nil,List.drop_zero] at full
  exact full

theorem run (D : Machine n a)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (s : Bank c k w t 0) :
    Call (0 : Position w) (offset c 5 w) (program D k) t t true
      (RootSuccessors.bits D (deadline k w.length)) := by
  exact run_with (fields := groupBits D) (R := group D k)
    (fun i _ bank => group_run D cap i bank) (width_boundary cap) s

def start (D : Machine n a) (k : Nat) := Control.branch clear (fun _ => program D k)

/-- No assumption about the old digits at slot four is needed. -/
theorem start_run (D : Machine n a)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (s : Ready c k w t 0 0) (valid : Valid c 6 w t) :
    let u := RegisterLoop.cleared c 4 w t
    Call (0 : Position w) (offset c 5 w) (start D k) t u true
      (RootSuccessors.bits D (deadline k w.length)) ∧ Bank c k w u 0 := by
  have bank := replace s valid List.length_replicate (Transfer.zeros _)
  exact ⟨branch (fun _ => program D k) (clearing valid) (run D cap bank),bank⟩

end ATL.Complexity.RootLoop
