import ATL.Complexity.ClaimBlock

/-! Test whether the linear pair number is a multiple of the circular width. -/
namespace ATL.Complexity.Residue
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop ClaimAddress ClaimInit

variable {n a k c m j : Nat} {w : Word} {t u v : Tape}

abbrev Frame (c k : Nat) (w : Word) (t u : Tape) :=
  Transfer.Unchanged c (timeSlot k) (addressSlot k) w t u

def change (k : Nat) := Control.branch (ClaimAdvance.program k .address) (fun _ =>
  Control.branch (AddressBoundary.program k) (fun hit =>
    if hit then Control.branch (ClaimAdvance.clearAddress k) (fun _ => pureFlag false)
    else pureFlag false))

theorem advance (s : Ready c k w t m j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : j < Circular.width (deadline k w.length)) :
    ∃ v, StateCount.Run c (0 : Position w) (change k) t v false ∧
      Ready c k w v m ((j+1) % Circular.width (deadline k w.length)) ∧ Frame c k w t v := by
  obtain ⟨u,inc,ok⟩ := ClaimAdvance.advance .address 0 s cap lt
  have mid : Ready c k w u m (j+1) := ok.1
  have test := AddressBoundary.address_test 0 mid cap
  have F : Frame c k w t u := fun x _ h => ok.2 x h h
  by_cases hit : j+1 = Circular.width (deadline k w.length)
  · obtain ⟨clear,done⟩ := ClaimAdvance.reset_address 0 mid
    obtain ⟨xs,len,stored,_⟩ := mid.counters.addressData
    rw [decide_eq_true hit] at test
    rw [hit,Nat.mod_self]
    refine ⟨_,?_,done,fun x g h => ?_⟩
    · unfold change
      apply Exec.branching _ inc
      apply Exec.branching _ test
      exact Exec.branching (fun _ => pureFlag false) clear (pure_exec false (by unfold offset; omega))
    · exact (Transfer.outside_write stored (List.length_replicate.trans len.symm)
        (by rwa [len])).trans (F x g h)
  · rw [decide_eq_false hit] at test
    rw [Nat.mod_eq_of_lt (by omega : j+1 < Circular.width (deadline k w.length))]
    refine ⟨u,?_,mid,F⟩
    unfold change
    apply Exec.branching _ inc
    exact Exec.branching _ test (pure_exec false (by unfold offset; omega))

def step (k : Nat) := Control.branch (call false (4-timeSlot k)) (fun zero =>
  if zero then pureFlag true else
    Control.branch (Decrement.dec (4-timeSlot k)) (fun _ => change k))

theorem trace (s : Ready c k w t m j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w)
    (lt : j < Circular.width (deadline k w.length)) :
    ∃ v, RegisterLoop.Trace (0 : Position w) (offset c 0 w) (offset c 4 w) (step k) t (m+1) v ∧
      Ready c k w v 0 ((j+m) % Circular.width (deadline k w.length)) ∧ Frame c k w t v := by
  induction m generalizing t j
  all_goals
    obtain ⟨xs,len,stored,val⟩ := s.counters.timeData
    have left := (positions k).1.tmpLeft
    have test := slot_call (i := (0 : Position w)) false s.counters.valid left (by decide)
      len stored (show offset c 0 w ≤ offset c (timeSlot k) w by unfold offset; omega)
    have old : layout (offset c (timeSlot k) w) xs t = t := stored
    rw [updated,test_digits,old] at test
  case zero =>
    rw [Nat.add_zero j,Nat.mod_eq_of_lt lt]
    rw [(zero_iff xs).mpr val] at test
    exact ⟨t,.last (Exec.branching _ test (pure_exec true (by unfold offset; omega))),s,
      fun _ _ _ => rfl⟩
  case succ m ih =>
    have nz : flag false xs = false := by
      cases h : flag false xs with
      | false => rfl
      | true => have := (zero_iff xs).mp h; omega
    rw [nz] at test
    have dec := Decrement.remote_exec (0 : Position w) (4-timeSlot k-1) s.counters.valid
      (show timeSlot k+(4-timeSlot k-1+1) < 5 by omega) len stored
    obtain ⟨ok,pred⟩ := Decrement.positive xs (by omega)
    rw [show 4-timeSlot k-1+1 = 4-timeSlot k by omega,
      show timeSlot k+(4-timeSlot k) = 4 by omega,ok] at dec
    have F : Transfer.Unchanged c (timeSlot k) (timeSlot k) w t
        (Decrement.changeAt c (timeSlot k) w xs t) :=
      fun _ h _ => Transfer.outside_write stored (Decrement.length_pred xs) (by rwa [len])
    have mid : Ready c k w (Decrement.changeAt c (timeSlot k) w xs t) m j :=
      ClaimAdvance.replace .time s (Decrement.valid_after s.counters.valid (by omega) len)
        F ((Decrement.length_pred xs).trans len) Decrement.target (by omega)
    obtain ⟨u,go,next,G⟩ := advance mid cap lt
    obtain ⟨v,tail,done,L⟩ := ih next (Nat.mod_lt _ (PairTraversal.width_pos _))
    rw [Nat.mod_add_mod,show j+1+m = j+m.succ by omega] at done
    refine ⟨v,.more ?_ tail,done,fun x h g => (L x h g).trans ((G x h g).trans (F x h h))⟩
    unfold step
    apply Exec.branching _ test
    exact Exec.branching (fun _ => change k)
      (Silent.widen dec (by unfold offset; omega) (Nat.le_refl _)) go

def inner (k : Nat) :=
  Control.branch (RegisterLoop.untilTrue (step k)) (fun _ =>
    Control.branch (call false (4-addressSlot k)) (fun flag =>
      Control.branch (ClaimAdvance.clearAddress k) (fun _ => pureFlag flag)))

def program (k : Nat) :=
  Control.branch (PreservingAdd.program 1 (5-timeSlot k) 2) (fun _ => (inner k).farther)

theorem run (bank : Bank c k w t m)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program k) t t
      (decide (m % Circular.width (deadline k w.length) = 0)) [] := by
  obtain ⟨ds,len,addr,val⟩ := bank.address
  have p := (positions k).1
  have slots : PreservingAdd.Positions 6 4 (timeSlot k) 3 5 :=
    ⟨⟨(Nat.ne_of_lt p.tmpLeft).symm,by decide,Nat.lt_trans p.tmpLeft (by decide),by decide⟩,
      by decide,p.tmpTarget.symm,by decide⟩
  have time := RootTarget.zero_slot bank.ready.counters.timeData
  have old := RootTarget.zero_slot bank.ready.counters.addressData
  have data : PreservingAdd.Triple c 6 4 (timeSlot k) 3 w t ds
      (Multiply.cleared c w) (Multiply.cleared c w) :=
    ⟨⟨bank.valid,len,List.length_replicate,addr,time⟩,List.length_replicate,
      bank.ready.counters.scratch⟩
  obtain ⟨u,copy,after,F⟩ := PreservingAdd.copy 0 slots data
  have ready : Ready c k w u m 0 := ClaimAdvance.replace .time bank.ready
    (fun r h => after.valid r (by omega)) F len after.target val
  obtain ⟨v,loop,done,G⟩ := trace ready cap (PairTraversal.width_pos _)
  rw [Nat.zero_add] at done
  obtain ⟨xs,sz,stored,eq⟩ := done.counters.addressData
  have test := slot_call (i := (0 : Position w)) false done.counters.valid p.source p.home
    sz stored (show offset c 0 w ≤ offset c (addressSlot k) w by unfold offset; omega)
  have oldv : layout (offset c (addressSlot k) w) xs v = v := stored
  have z : flag false xs = decide (m % Circular.width (deadline k w.length) = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [zero_iff,eq,decide_eq_true_eq]
  rw [updated,test_digits,oldv,z] at test
  obtain ⟨clear,last⟩ := ClaimAdvance.reset_address 0 done
  have same : RegisterLoop.cleared c (addressSlot k) w v = t := by
    funext x
    by_cases h : Transfer.Outside (offset c (addressSlot k) w) (widthAt c w) x
    · by_cases g : Transfer.Outside (offset c (timeSlot k) w) (widthAt c w) x
      · exact (Transfer.outside_write stored (List.length_replicate.trans sz.symm)
          (by rwa [sz])).trans ((G x g h).trans (F x g g))
      · exact PreservingAdd.agree_digits time (RootTarget.zero_slot last.counters.timeData)
          (by rwa [Multiply.cleared,List.length_replicate])
    · exact PreservingAdd.agree_digits old (RootTarget.zero_slot last.counters.addressData)
        (by rwa [Multiply.cleared,List.length_replicate])
  rw [same] at clear
  have inside : StateCount.Run c (0 : Position w) (inner k) u t
      (decide (m % Circular.width (deadline k w.length) = 0)) := by
    unfold inner
    apply Exec.branching _ loop.execution
    apply Exec.branching _ test
    exact Exec.branching _ clear (pure_exec _ (by unfold offset; omega))
  exact branch (fun _ => (inner k).farther) (quiet copy)
    (farther (after.valid.neighbours 4 (by decide)) (bank.valid.neighbours 4 (by decide))
      (quiet inside))

end ATL.Complexity.Residue
