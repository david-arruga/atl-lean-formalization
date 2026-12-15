import ATL.Complexity.ProgramIndex
import ATL.Complexity.WordValidator

/-! Exact projections of the indexed tape and the total preparation
machine. Validation precedes indexing and restores the original input. -/
namespace ATL.Complexity.ProgramMarks
open Encoding Instructions DecisionSeq DecisionLink BitTrack OpPositions ProgramIndex

theorem offset {k p : Nat} (ops : List (Op k p)) (i : Nat) :
    starts (2+i) ops = (starts i ops).map (2+·) := by
  induction ops generalizing i with
  | nil => rfl
  | cons o os ih => rw [starts,starts,List.map_cons,Nat.add_assoc,ih]

theorem marked_iff (x : GameInput) (i : Int) :
    (BitTrack.read (result x i)).1 = true ↔ ∃ j ∈ startsAt x, i = j := by
  unfold result IndexPass.output BitTrack.tape
  rw [unpack]
  dsimp only
  rw [marked,offset]
  simp only [clear,Bool.false_eq_true,false_or,List.mem_map,startsAt]
  constructor
  · rintro ⟨_,⟨j,h,rfl⟩,e⟩
    exact ⟨j,h,by omega⟩
  · rintro ⟨j,h,rfl⟩
    exact ⟨2+j,⟨j,h,rfl⟩,by omega⟩

theorem unchanged (x : GameInput) (i : Nat) :
    (BitTrack.read (result x i)).2 = Machine.initialTape (encodeGame x) i := by
  unfold result IndexPass.output BitTrack.tape
  rw [unpack,split]
  dsimp only [payload,Machine.initialTape,AuxHeader.aux]
  rw [if_neg (by omega),if_neg (by omega),show ((i : Int)+2).toNat = i+2 by omega,
    Int.toNat_natCast]
  rfl

abbrev prepare := follow (AlphabetLift.extend 12 WordValidator.machine) ProgramIndex.machine

theorem complete (w : Word) :
    ∃ t ≤ 223*(w.length+5)^6, prepare.FirstHalt w t (GameScan.valid w) ∧
      ∀ x, w = encodeGame x → (prepare.run w t).head = w.length ∧
        (prepare.run w t).tape = result x := by
  obtain ⟨t,le,i,v,a,post⟩ := WordValidator.call w
  have b := AlphabetLift.call 12 a
  rw [AlphabetLift.initial] at b
  unfold WordValidator.time at le
  cases e : GameScan.valid w with
  | false =>
    rw [e] at b
    refine ⟨t,by omega,(initial (fail _ b)).1,?_⟩
    intro x h
    exact False.elim (Bool.false_ne_true (e.symm.trans ((GameScan.valid_iff ..).mpr ⟨x,h⟩)))
  | true =>
    obtain ⟨rfl,rfl⟩ := post e
    rw [e,AlphabetLift.initial] at b
    obtain ⟨x,rfl⟩ := (GameScan.valid_iff w).mp e
    obtain ⟨u,l,c⟩ := ProgramIndex.call x
    obtain ⟨h,head,tape⟩ := initial (pass b c)
    refine ⟨t+u,by omega,h,?_⟩
    intro y eq
    have same := congrArg decodeGame eq
    simp at same
    subst y
    exact ⟨head,tape⟩

end ATL.Complexity.ProgramMarks
