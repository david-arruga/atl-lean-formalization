import ATL.Complexity.IndexMarker

/-! Add a target to the high bit, then emit one root successor. -/
namespace ATL.Complexity.RootTarget
open Transducer Adjacent BinaryCounter RegisterMove RegisterAccess RegisterBranch Encoding
open ClaimGame ClaimGame.Stream ClaimAddress RootSuccessors
open Multiply (cleared)

variable {n a H k c r b : Nat} {w xs : Word} {t u : Tape} {M : Transducer r 1}

theorem zero_slot {x : Nat} (h : ∃ ds, ds.length = widthAt c w ∧
    Stores t (offset c x w) ds ∧ value ds = 0) :
    Stores t (offset c x w) (cleared c w) := by
  obtain ⟨ds,len,stored,val⟩ := h
  have eq := RegisterLoop.zero_digits ds val
  rw [len] at eq
  rwa [show cleared c w = ds from eq.symm]

theorem frame (s : ClaimInit.Ready c k w t 0 0) (len : xs.length = widthAt c w) :
    Transfer.Unchanged c 3 3 w t (layout (offset c 3 w) xs t) := by
  intro j away _
  exact Transfer.outside_write s.counters.scratch (len.trans List.length_replicate.symm)
    (by rwa [cleared,List.length_replicate])

theorem recover (s : ClaimInit.Ready c k w t 0 0) (len : xs.length = widthAt c w)
    (stored : Stores u (offset c 3 w) xs) (same : Transfer.Unchanged c 3 3 w t u) :
    u = layout (offset c 3 w) xs t := by
  funext j
  by_cases out : Transfer.Outside (offset c 3 w) (widthAt c w) j
  · exact (same j out out).trans (frame s len j out out).symm
  · exact PreservingAdd.agree_digits (stores_of_agreement _ _ _ t (fun _ _ _ => rfl))
      stored (by rwa [len])

def add (k m : Nat) := StateCount.affine (4-ClockRound.target k) 1 (4-addressSlot k) 0 m

def clockAdd (k a m : Nat) :=
  StateCount.affine (4-ClockRound.target k) 1 (4-addressSlot k) a m

theorem clock_add_run (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w) (a m : Nat)
    (fit : value xs + a * deadline k w.length + m < 2^widthAt c w) :
    ∃ ys f, ys.length = widthAt c w ∧ value ys = value xs + a * deadline k w.length + m ∧
      StateCount.Run c i (clockAdd k a m) (layout (offset c 3 w) xs t)
        (layout (offset c 3 w) ys t) f := by
  obtain ⟨hs,sz,clock,hval⟩ := s.clock
  have p := (StateCount.placement k).2.2.toPositions
  have F := frame s len
  have data : StateCount.Data c (ClockRound.target k) 3 (addressSlot k) w
      (layout (offset c 3 w) xs t) hs xs :=
    ⟨⟨s.counters.valid.replace ⟨3,by decide⟩ xs len,sz,len,
      F.other p.distinct p.distinct sz clock,stores_of_agreement _ _ _ t (fun _ _ _ => rfl)⟩,
      List.length_replicate,F.other p.tmpTarget p.tmpTarget List.length_replicate
        (zero_slot s.counters.addressData)⟩
  obtain ⟨u,ys,f,run,d,val,G⟩ := StateCount.affine_run i p data a m
    (by rwa [hval])
  rw [hval] at val
  rw [recover s d.targetWidth d.target (fun j h g => (G j h g).trans (F j h g))] at run
  exact ⟨ys,f,d.targetWidth,val,run⟩

theorem add_run (i : Position w) (s : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w) (m : Nat) (fit : value xs + m < 2^widthAt c w) :
    ∃ ys f, ys.length = widthAt c w ∧ value ys = value xs + m ∧
      StateCount.Run c i (add k m) (layout (offset c 3 w) xs t)
        (layout (offset c 3 w) ys t) f := by
  simpa only [clockAdd,add,Nat.zero_mul,Nat.add_zero] using
    clock_add_run i s len 0 m (by rwa [Nat.zero_mul,Nat.add_zero])

/-- Only the proof mentions the input-dependent target. The routine is fixed. -/
def Writes (k : Nat) (R : Routine) (v : StateId n a H) (c : Nat) (w : Word) :=
  ∀ {t : Tape} {xs : Word}, (i : Position w) → ClaimInit.Ready c k w t 0 0 →
    xs.length = widthAt c w → value xs = 2^indexWidth (stateCount n a H) →
    ∃ ys f, ys.length = widthAt c w ∧ value ys = PaddedIndex.marked v ∧
      StateCount.Run c i R (layout (offset c 3 w) xs t) (layout (offset c 3 w) ys t) f

theorem lose (k : Nat) (cap : ceiling n a H < 2^widthAt c w) :
    Writes k (add k 2) ((states n a H).encode .lose) c w := by
  intro t xs i s len val
  have fit := IndexMarker.marked_fit cap ((states n a H).encode .lose)
  rw [PaddedIndex.marked,← val] at fit ⊢
  exact add_run i s len 2 fit

def emit (M : Transducer r 1) (R : Routine) := (M.chain R.runOn).chain PaddedIndex.scan

theorem append {R : Routine} {v : StateId n a H}
    (write : Writes k R v c w) (first : M.FirstHalt w b)
    (head : (M.run w b).head = offset c 4 w) (s : ClaimInit.Ready c k w t 0 0)
    (len : xs.length = widthAt c w) (val : value xs = 2^indexWidth (stateCount n a H))
    (loaded : (M.run w b).tape = layout (offset c 3 w) xs t) :
    let N := emit M R
    ∃ d, N.FirstHalt w d ∧ (N.run w d).input = (M.run w b).input ∧
      (N.run w d).head = offset c 4 w ∧ (N.run w d).tape = t ∧
      ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
      N.output w d = M.output w b ++ putIndex v [] ∧ N.space w d = M.space w b := by
  obtain ⟨ys,f,sz,eq,run⟩ := write (M.run w b).input s len val
  obtain ⟨j,h,state,out,peak⟩ := Exec.chain_run run first rfl head loaded
  obtain ⟨d,halt,cursor,home,tape,ready,o,space⟩ := PaddedIndex.from_scratch_slot v h
    (by rw [state]; rfl) s sz (by rw [state]; rfl) eq
  rw [state] at cursor
  rw [out] at o
  exact ⟨d,halt,cursor,home,tape,ready,o,space.trans peak⟩

def control (D : Machine n a) : Fin n := ⟨0,Nat.zero_lt_of_lt D.start.isLt⟩

def firstTarget (D : Machine n a) (H : Nat) :=
  destination D (⟨0,by unfold Circular.width; omega⟩ : Circular.Index H)
    ⟨0,by omega⟩ (control D)

theorem split_zero {m : Nat} (h : 0 < m) :
    ∃ tail, List.finRange m = ⟨0,h⟩ :: tail := by
  cases m with
  | zero => omega
  | succ m => exact ⟨_,List.finRange_succ⟩

theorem first_bits (D : Machine n a) (H : Nat) :
    ∃ tail, bits D H = putIndex (firstTarget D H) [] ++ tail := by
  obtain ⟨_,hi⟩ := split_zero (show 0 < Circular.width H by unfold Circular.width; omega)
  obtain ⟨_,hs⟩ := split_zero (show 0 < 3+a by omega)
  obtain ⟨_,hq⟩ := split_zero (Nat.zero_lt_of_lt D.start.isLt)
  unfold bits
  simp only [hi,hs,hq,List.flatMap_cons,List.append_assoc]
  exact ⟨_,rfl⟩

def start (n a H : Nat) := RootRow.start (stateCount n a H) + (rootCount n a H + 4)

theorem prefix_of_split {word field tail : Word} {L : Nat}
    (eq : word = word.take L ++ field ++ tail) (pos : 0 < field.length) :
    word.take (L + field.length) = word.take L ++ field := by
  have le : L ≤ word.length := by
    have e := congrArg List.length eq
    rw [List.length_append,List.length_append,List.length_take] at e
    omega
  have len : (word.take L ++ field).length = L + field.length := by
    rw [List.length_append,List.length_take,Nat.min_eq_left le]
  rw [← len]
  exact (congrArg (List.take (word.take L ++ field).length) eq).trans
    (by rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length])

theorem first_prefix (D : Machine n a) (k : Nat) (w : Word) :
    let H := deadline k w.length
    let word := streamedWord D k w
    word.take (start n a H + indexWidth (stateCount n a H)) =
      word.take (start n a H) ++ putIndex (firstTarget D H) [] := by
  intro H word
  obtain ⟨tail,eq⟩ := RootRow.split_stream D k w
  obtain ⟨rest,h⟩ := first_bits D H
  rw [← RootRow.prefix_eq,← bits_eq,h,← List.append_assoc,List.append_assoc _ rest] at eq
  have len : (putIndex (firstTarget D H) []).length = indexWidth (stateCount n a H) := by
    rw [putIndex_length]; rfl
  rw [← len]
  exact prefix_of_split eq (by rw [len]; exact indexWidth_pos _)

def machine (n a c k : Nat) (R : Routine) := emit (IndexMarker.machine n a c k) R

def FirstField (D : Machine n a) (k : Nat) (R : Routine) : Prop :=
  ∃ c : Nat, ∀ w : Word,
    let I := ClaimInit.machine c k
    let N := machine n a c k R
    let H := deadline k w.length
    ceiling n a H < 2^widthAt c w ∧
    ∃ v d, I.FirstHalt w v ∧ N.FirstHalt w d ∧
      N.output w d = (streamedWord D k w).take
        (start n a H + indexWidth (stateCount n a H)) ∧
      (N.run w d).input = 0 ∧ (N.run w d).head = offset c 4 w ∧
      (N.run w d).tape = (I.run w v).tape ∧
      ClaimInit.Ready c k w (N.run w d).tape 0 0 ∧
      N.space w d = I.space w v ∧
      N.space w d ≤ (4+5*(3*c+2))*(w.length+2).log2

theorem first_field (D : Machine n a) (k : Nat) (R : Routine)
    (write : ∀ (c : Nat) (w : Word), ceiling n a (deadline k w.length) < 2^widthAt c w →
      Writes k R (firstTarget D (deadline k w.length)) c w) : FirstField D k R := by
  obtain ⟨c,all⟩ := IndexMarker.before_target D k
  refine ⟨c,fun w => ?_⟩
  obtain ⟨cap,_,v,b,xs,hv,hb,out,pos,head,s,len,val,loaded,peak,bound⟩ := all w
  obtain ⟨d,h,cursor,home,tape,ready,o,space⟩ :=
    append (write c w cap) hb head s len val loaded
  rw [out] at o
  have written := o.trans (first_prefix D k w).symm
  exact ⟨cap,v,d,hv,h,written,cursor.trans pos,home,tape,ready,space.trans peak,
    Nat.le_trans (Nat.le_of_eq space) bound⟩

/-- Both an absent answer and an explicit negative answer select Lose. -/
theorem first_lose (D : Machine n a) (k : Nat) (h : D.answer (control D) ≠ some true) :
    FirstField D k (add k 2) := by
  apply first_field
  intro c w cap
  rw [firstTarget,destination,if_neg h]
  exact lose k cap

end ATL.Complexity.RootTarget
