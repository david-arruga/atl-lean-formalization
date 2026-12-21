import ATL.Complexity.SeedBlock

/-! A linear counter for all positive-time claim groups and challenge groups.
The excluded value is H times the circular width. -/
namespace ATL.Complexity.PairLimit
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress LiveTarget OutputLoop
open Multiply (cleared)

variable {n a k c j : Nat} {w : Word} {t : Tape}

theorem positive (k : Nat) (w : Word) : 0 < ChallengeRows.count (deadline k w.length) := by
  have h := (Circular.bits_spec w.length ((w.length+2)^k)).1
  exact Nat.mul_pos (by unfold deadline; omega) (PairTraversal.width_pos _)

theorem fits_count {H B : Nat} (cap : ceiling n a H < B) : ChallengeRows.count H < B := by
  have pos : 1 ≤ cellCount n a := Nat.mul_pos (by omega) (by omega)
  have le : ChallengeRows.count H ≤ claims n a H := by
    unfold ChallengeRows.count claims
    exact Nat.mul_le_mul (Nat.le_succ H) (by simpa using Nat.mul_le_mul_left (Circular.width H) pos)
  unfold ceiling stateCount at cap
  omega

def reset (flag : Bool) :=
  Control.branch (RegisterLoop.untilTrue (InputLookup.step 2)) (fun _ => pureFlag flag)

def compareAt (k : Nat) := TimeBoundary.compare 2 (5-timeSlot k) 1

def program (k : Nat) :=
  Control.branch (RootChoice.scaled 1 k).farther (fun _ =>
    Control.branch (compareAt k) reset)

theorem load (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    ∃ ds, ds.length = widthAt c w ∧ value ds = ChallengeRows.count (deadline k w.length) ∧
      Call (0 : Position w) (offset c 5 w) (RootChoice.scaled 1 k).farther t
        (layout (offset c 3 w) ds t) true [] := by
  have zero : value (cleared c w) = 0 := Transfer.zeros _
  have len : (cleared c w).length = widthAt c w := List.length_replicate
  obtain ⟨ds,sz,val,run⟩ := RootChoice.scaled_run 1 0 bank.ready len
    (by rw [Nat.mul_one]; exact (capacity _ _ _ cap).2)
    (by rw [zero,Nat.zero_add,Nat.mul_one,Nat.mul_comm]; exact fits_count cap)
  rw [zero,Nat.zero_add,Nat.mul_one,Nat.mul_comm] at val
  rw [bank.ready.counters.scratch] at run
  exact ⟨ds,sz,val,farther (bank.valid.neighbours 4 (by decide))
    ((bank.valid.replace ⟨3,by decide⟩ ds sz).neighbours 4 (by decide)) (quiet run)⟩

theorem compareStored {ds : Word} (bank : Bank c k w t j)
    (len : ds.length = widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (compareAt k)
      (layout (offset c 3 w) ds t) (layout (offset c 3 w) ds t)
      (decide (j = value ds)) [] := by
  obtain ⟨xs,sz,addr,eq⟩ := bank.address
  have p := (positions k).1
  have place : PreservingAdd.Positions 6 3 (timeSlot k) 4 5 :=
    ⟨⟨p.tmpTarget.symm,by decide,Nat.lt_trans p.tmpLeft (by decide),by decide⟩,
      by decide,(Nat.ne_of_lt p.tmpLeft).symm,by decide⟩
  have F := RootTarget.frame bank.ready len
  have data : PreservingAdd.Triple c 6 3 (timeSlot k) 4 w (layout (offset c 3 w) ds t)
      ds (cleared c w) xs :=
    ⟨⟨bank.valid.replace ⟨3,by decide⟩ ds len,len,List.length_replicate,
      stores_of_agreement _ _ _ t (fun _ _ _ => rfl),
      F.other p.tmpTarget p.tmpTarget List.length_replicate
        (RootTarget.zero_slot bank.ready.counters.timeData)⟩,
      sz,F.other (by decide) (by decide) sz addr⟩
  have compare := TimeBoundary.equal_run 0 place data
  rw [eq] at compare
  exact quiet compare

theorem clearStored {ds : Word} (bank : Bank c k w t j)
    (len : ds.length = widthAt c w) (flag : Bool) :
    Call (0 : Position w) (offset c 5 w) (reset flag)
      (layout (offset c 3 w) ds t) t flag [] := by
  have valid := bank.valid.replace ⟨3,by decide⟩ ds len
  have stored : Stores (layout (offset c 3 w) ds t) (offset c 3 w) ds :=
    stores_of_agreement _ _ _ t (fun _ _ _ => rfl)
  have clear := (ClaimInit.countdown 0 (by decide : 3 < 5) (by decide)
    valid len stored).execution
  rw [RegisterLoop.cleared,RegisterLoop.overwrite _ _ _ _ (len.trans List.length_replicate.symm),
    show layout (offset c 3 w) (List.replicate (widthAt c w) false) t = t
      from bank.ready.counters.scratch] at clear
  exact quiet (Exec.branching (fun _ => pureFlag flag) clear (pure_exec flag (by unfold offset; omega)))

/-- Compare the live counter to a computed limit, then clear the limit.
The loading routine can be reused with different loop endpoints. -/
theorem checkLoaded {R : Routine} {limit : Nat} (bank : Bank c k w t j)
    (loaded : ∃ ds, ds.length = widthAt c w ∧ value ds = limit ∧
      Call (0 : Position w) (offset c 5 w) R t (layout (offset c 3 w) ds t) true []) :
    Call (0 : Position w) (offset c 5 w)
      (Control.branch R (fun _ => Control.branch (compareAt k) reset)) t t
      (decide (j = limit)) [] := by
  obtain ⟨ds,len,val,one⟩ := loaded
  have compare := compareStored bank len
  rw [val] at compare
  exact branch (fun _ => Control.branch (compareAt k) reset) one
    (branch reset compare (clearStored bank len _))

theorem check (bank : Bank c k w t j)
    (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    Call (0 : Position w) (offset c 5 w) (program k) t t
      (decide (j = ChallengeRows.count (deadline k w.length))) [] := by
  exact checkLoaded bank (load bank cap)

theorem boundary (cap : ceiling n a (deadline k w.length) < 2^widthAt c w) :
    RootLoop.Boundary c k w (program k) (ChallengeRows.count (deadline k w.length)) :=
  ⟨positive k w,fits_count cap,fun s => check s cap⟩

end ATL.Complexity.PairLimit
