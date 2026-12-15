import ATL.Complexity.SecondClaim

/-! Copy a live address, probe once, and allow the selected continuation to emit. -/
namespace ATL.Complexity.LiveProbe
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream LiveTarget OutputLoop

variable {c k j : Nat} {w xs : Word} {t u v : Tape} {f : Bool}

/-- A one-bit emitter with a true exit and no motion. -/
def bit (x : Bool) : Routine where
  n := 3
  runOn := ⟨0,fun q => q != 0,fun _ _ s => ⟨2,.stay,s,.stay,some x⟩⟩
  exit b := if b then 2 else 1
  readFlag q := q == 2
  live := rfl
  final b := by cases b <;> rfl
  decode b := by cases b <;> rfl

theorem bit_run (x : Bool) (h : Nat) :
    Call (0 : Position w) h (bit x) t t true [x] := by
  have keep : (fun y => if y = h then t h else t y) = t := by
    funext y
    by_cases e : y = h <;> simp [e]
  refine Segment.step (o := some x) ?_ (Nat.le_refl _)
  simp [tick,bit,cell,shift,move,keep]

theorem fixed (xs : Word) (h : Nat) :
    Call (0 : Position w) h (series bit xs) t t true xs := by
  have eq : xs.flatMap (fun x => [x]) = xs := by
    induction xs <;> simp_all
  have send := series_run (w := w) (t := t) bit (fun x => [x]) xs (fun x => bit_run x h)
  rwa [eq] at send

open ProbeDispatch.Branch in
theorem dispatch (R : Routine) (K : Option Bool → Routine) {b : Option Bool} {lo h : Nat}
    (scan : Silent (InputLookup.Scan.control R) lo h (cell (0 : Position w) (InputLookup.Scan.control R).start h t)
      (cell 0 (InputLookup.Scan.result R b) h u))
    (arm : Call (0 : Position w) h (K b) u v f xs) :
    Call (0 : Position w) h (routine R K) t v f xs := by
  have one : Segment (machine R K) h (cell (0 : Position w) (route R K (InputLookup.Scan.control R).start) h t)
      (cell 0 (route R K (InputLookup.Scan.result R b)) h u) [] := (silent scan).transfer (scan_sim R K)
  have two : Segment (machine R K) h (cell (0 : Position w) (enter R K b (K b).runOn.start) h u)
      (cell 0 (enter R K b ((K b).exit f)) h v) xs := Segment.transfer arm (arm_sim R K b)
  rw [handoff] at one
  rw [ProbeDispatch.Branch.finish] at two
  exact one.join two

def copy (k : Nat) := PreservingAdd.program 1 2 (5-ClaimAddress.timeSlot k)

theorem read_address (bank : Bank c k w t j) :
    ∃ u, Exec (0 : Position w) (offset c 0 w) (offset c 5 w) (copy k) t u true ∧
      Silent (InputLookup.machine 2) (offset c 3 w) (offset c 5 w)
        (cell (0 : Position w) (InputLookup.machine 2).start (offset c 5 w) u)
        (cell 0 (InputLookup.Scan.result (InputLookup.step 2) w[j]?) (offset c 5 w) t) := by
  obtain ⟨ds,len,addr,val⟩ := bank.address
  have time := (ClaimAddress.positions k).1
  have p : PreservingAdd.Positions 6 4 3 (ClaimAddress.timeSlot k) 5 :=
    ⟨⟨by decide,by decide,by decide,by decide⟩,Nat.ne_of_lt time.tmpLeft,
      time.tmpTarget,Nat.lt_trans time.tmpLeft (by decide)⟩
  have data : PreservingAdd.Triple c 6 4 3 (ClaimAddress.timeSlot k) w t
      ds (Multiply.cleared c w) (Multiply.cleared c w) :=
    ⟨⟨bank.valid,len,List.length_replicate,addr,bank.ready.counters.scratch⟩,
      List.length_replicate,RootTarget.zero_slot bank.ready.counters.timeData⟩
  obtain ⟨u,run,after,F⟩ := PreservingAdd.copy 0 p data
  obtain ⟨v,scan,_,clear,G⟩ := InputLookup.lookup 0 (by decide : 3 < 5) (by decide)
    after.valid len after.target
  rw [ClaimAddress.restore bank.ready.counters.scratch clear F G,Fin.val_zero,Nat.zero_add,val]
    at scan
  exact ⟨u,Silent.widen run (by unfold PreservingAdd.leftEnd Transfer.low offset; omega)
    (Nat.le_refl _),scan⟩

def probeAt (k : Nat) (K : Option Bool → Routine) :=
  Control.branch (copy k) (fun _ => ProbeDispatch.Branch.routine (InputLookup.step 2) K)

theorem probe_run (K : Option Bool → Routine) (bank : Bank c k w t j)
    (arm : Call (0 : Position w) (offset c 5 w) (K w[j]?) t u f xs) :
    Call (0 : Position w) (offset c 5 w) (probeAt k K) t u f xs := by
  obtain ⟨v,one,two⟩ := read_address bank
  exact branch (fun _ => ProbeDispatch.Branch.routine (InputLookup.step 2) K)
    (quiet one) (dispatch _ K (b := w[j]?) two arm)

def inspect (k : Nat) (K : Bool → Option Bool → Routine) :=
  Control.branch (call false 1) (fun zero => probeAt k (K zero))

theorem inspect_run (K : Bool → Option Bool → Routine) (bank : Bank c k w t j)
    (arm : Call (0 : Position w) (offset c 5 w) (K (decide (j = 0)) w[j]?) t u f xs) :
    Call (0 : Position w) (offset c 5 w) (inspect k K) t u f xs := by
  obtain ⟨ds,len,stored,val⟩ := bank.address
  have test := slot_call (i := (0 : Position w)) false bank.valid
    (by decide : 4 < 5) (by decide) len stored (Nat.le_refl _)
  have old : layout (offset c 4 w) ds t = t := stored
  have flagEq : flag false ds = decide (j = 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [zero_iff,val,decide_eq_true_eq]
  rw [updated,test_digits,old,flagEq] at test
  exact branch (fun zero => probeAt k (K zero)) (quiet test) (probe_run _ bank arm)

end ATL.Complexity.LiveProbe
