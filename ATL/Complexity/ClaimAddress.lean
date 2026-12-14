import ATL.Complexity.ProbeDispatch

/-! Load a claim address on demand and restore the whole tape before dispatch. -/
namespace ATL.Complexity.ClaimAddress
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch
open ClaimGame ClaimGame.Stream
open Multiply (cleared)

def timeSlot (k : Nat) := if ClockRound.target k = 0 then 1 else 0
def addressSlot (k : Nat) := if ClockRound.target k = 2 then 1 else 2

theorem positions (k : Nat) :
    PreservingAdd.Positions 5 (addressSlot k) 3 (timeSlot k) 4 ∧
    timeSlot k ≠ ClockRound.target k ∧ addressSlot k ≠ ClockRound.target k ∧
    ClockRound.target k < 3 := by
  unfold timeSlot addressSlot ClockRound.target ClockPower.slot
  split
  · exact ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide⟩
  · split <;> exact ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide⟩

def copy (k : Nat) :=
  PreservingAdd.program (4-addressSlot k) 1 (4-timeSlot k)

def route (k : Nat) (K : Option Bool → Routine) (zero : Bool) :=
  if zero then Control.branch (copy k) (fun _ => ProbeDispatch.choose K true)
  else K none

def program (k : Nat) (K : Option Bool → Routine) :=
  Control.branch (call false (4-timeSlot k)) (route k K)

variable {c k n a H : Nat} {w : List Bool} {t u v : Tape}

structure Counters (c k : Nat) (w : List Bool) (t : Tape) (time address : Nat) : Prop where
  valid : Valid c 5 w t
  timeData : ∃ ys, ys.length = widthAt c w ∧ Stores t (offset c (timeSlot k) w) ys ∧
    value ys = time
  addressData : ∃ xs, xs.length = widthAt c w ∧ Stores t (offset c (addressSlot k) w) xs ∧
    value xs = address
  scratch : Stores t (offset c 3 w) (cleared c w)

theorem restore (old : Stores t (offset c 3 w) (cleared c w))
    (new : Stores v (offset c 3 w) (cleared c w))
    (first : Transfer.Unchanged c 3 3 w t u)
    (last : Transfer.Unchanged c 3 3 w u v) : v = t := by
  funext x
  by_cases away : Transfer.Outside (offset c 3 w) (widthAt c w) x
  · exact (last x away away).trans (first x away away)
  · exact PreservingAdd.agree_digits old new (by simpa [cleared])

/-- At time zero the time register doubles as the copy workspace.
The lookup consumes the copy, so even out-of-range reads restore t. -/
theorem copy_lookup {x : Nat} (s : Counters c k w t 0 x) :
    ∃ u, Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (copy k) t u true ∧
      Silent (InputLookup.machine 1) (offset c 0 w) (offset c 4 w)
        (cell (0 : Position w) (InputLookup.machine 1).start (offset c 4 w) u)
        (cell 0 (InputLookup.Scan.result (InputLookup.step 1) w[x]?) (offset c 4 w) t) := by
  obtain ⟨xs,len,addr,val⟩ := s.addressData
  obtain ⟨ys,size,timer,zero⟩ := s.timeData
  have zlen : (cleared c w).length = widthAt c w := List.length_replicate
  have eq : ys = cleared c w := PreservingAdd.unique_bits (size.trans zlen.symm)
    (zero.trans (Transfer.zeros _).symm)
  subst ys
  have data : PreservingAdd.Triple c 5 (addressSlot k) 3 (timeSlot k) w t
      xs (cleared c w) (cleared c w) :=
    ⟨⟨s.valid,len,zlen,addr,s.scratch⟩,size,timer⟩
  obtain ⟨u,run,after,frame⟩ := PreservingAdd.copy 0 (positions k).1 data
  obtain ⟨v,scan,_,clear,frame'⟩ :=
    InputLookup.lookup 0 (by decide : 3 < 4) (by decide) after.valid len after.target
  have same := restore s.scratch clear frame frame'
  rw [same,Fin.val_zero,Nat.zero_add,val] at scan
  have low : offset c 0 w ≤ PreservingAdd.leftEnd c (addressSlot k) 3 (timeSlot k) w := by
    unfold PreservingAdd.leftEnd Transfer.low offset
    omega
  exact ⟨u,Silent.widen run low (Nat.le_refl _),
    scan.widen (by unfold offset; omega) (Nat.le_refl _)⟩

/-- The selected continuation starts on the original tape. Positive
times bypass both the copy and the scan. -/
theorem execute (time : Fin (H+1)) (index : Circular.Index H) (x : Cell n a)
    (s : Counters c k w t time.val index.val)
    (K : Option Bool → Routine) {f : Bool}
    (arm : Exec (0 : Position w) (offset c 0 w) (offset c 4 w)
      (K (probe w (.claim time index x))) t v f) :
    Exec (0 : Position w) (offset c 0 w) (offset c 4 w) (program k K) t v f := by
  obtain ⟨ys,len,timer,val⟩ := s.timeData
  have test := ProbeDispatch.claim_gate time index x (positions k).1.tmpLeft
    s.valid len timer val
  apply Exec.branching (route k K) test
  rcases time with ⟨_ | m,h⟩
  · obtain ⟨u,run,scan⟩ := copy_lookup (x := index.val) s
    exact Exec.branching (fun _ => ProbeDispatch.choose K true) run
      (ProbeDispatch.Branch.execute (InputLookup.step 1) K
        (b := w[index.val]?) scan arm)
  · exact arm

/-- Linking requires a proof only for the semantic continuation on
the incoming tape. Its final tape and flag are passed through exactly.
In particular a continuation preserving the deadline keeps that guarantee. -/
theorem chain_claim {z b : Nat} {M : Transducer z 1}
    (time : Fin (deadline k w.length+1)) (index : Circular.Index (deadline k w.length))
    (x : Cell n a) (K : Option Bool → Routine)
    (first : M.FirstHalt w b) (input : (M.run w b).input = 0)
    (head : (M.run w b).head = offset c 4 w)
    (s : Counters c k w (M.run w b).tape time.val index.val)
    {f : Bool} (arm : Exec (0 : Position w) (offset c 0 w) (offset c 4 w)
      (K (probe w (.claim time index x))) (M.run w b).tape v f) :
    let R := program k K
    let N := M.chain R.runOn
    ∃ d, N.FirstHalt w d ∧ N.run w d = cell 0 (rightLabel z (R.exit f)) (offset c 4 w) v ∧
      N.output w d = M.output w b ∧ N.space w d = M.space w b :=
  (execute time index x s K arm).chain_run first input head rfl

/-- Both counters fit the existing stream width, even at their
one-past-the-end values for the enclosing enumeration. -/
theorem capacity (n a H : Nat) (cap : ceiling n a H < 2^widthAt c w) :
    H+1 < 2^widthAt c w ∧ Circular.width H < 2^widthAt c w := by
  unfold ceiling Circular.width at *
  omega

end ATL.Complexity.ClaimAddress
