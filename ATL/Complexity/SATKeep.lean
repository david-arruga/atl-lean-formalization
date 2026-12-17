import ATL.Complexity.SATStable

/-! Decide the output bit for any variant at any constructor mark.
Unselected addresses and illegal variants return false at once. -/
namespace ATL.Complexity.SATKeep
open Encoding SATPins SATTracks DecisionLink DecisionSeq SATSite SATVirtual SATFlags
open SATVisit SATPrior

def validate (k : Kind) :=
  follow (keep (SATPins.write .left true .stay))
    (BooleanLink.machine (fun b _ => b) (SATVariant.ready .left k).2
      (keep (SATClear.erase .left)))

def guard (k : Kind) := follow probe (TrackProduct.lift out (validate k))
def machine (k : Kind) := follow (guard k) (SATPrior.machine k)

def price (n : Nat) := 4*n+20
def budget (n : Nat) := price n + SATPrior.budget n

variable (x : FormulaInput)

local notation "B" => List.length (encodeFormula x)

def allowed (i : Nat) (k : Kind) := selected x i && decide (k ∈ kinds (source x i))
def bit (i : Nat) (k : Kind) := allowed x i k && fresh x ⟨i,k⟩

theorem flag (i : Nat) : Call probe i (tape x) 1 (selected x i) i (tape x) := by
  have a : active (tape x i) = selected x i := by
    simp [active,tape,TrackProduct.joinTape,out,TrackProduct.plain,track,SATFresh.clean,box,
      TrackProduct.tape,TrackProduct.unpack,tags,roundtrip,flags,empty,selected,SATDistinct.flag,
      SATDistinct.output,SATPhysical.physical,SATPhysical.twice,board]
  have path := InputCursor.unchanged (M := probe) (i := i) (p := 0)
    (q := if active (tape x i) then 1 else 2) (m := .stay) (s := tape x) rfl rfl rfl
  rw [Motion.offset,Int.add_zero] at path
  refine ⟨_,path,?_⟩
  rw [a]
  cases selected x i <;> rfl

theorem check (i : Nat) (m : Mark x i) (k : Kind) :
    ∃ t ≤ price B, Call (guard k) i (tape x) t (allowed x i k) i (tape x) := by
  have a := flag x i
  rw [allowed]
  cases e : selected x i <;> rw [e] at a
  · exact ⟨_,by unfold price; omega,fail _ a⟩
  obtain ⟨lt,le⟩ := SATLocate.bounds x i m
  have start := keeping empty (SATTrial.put x empty .left i rfl)
  obtain ⟨_,ht,j,hj,path⟩ := SATVariant.legal (p := SATTrial.anchor i) (z := .left)
    rfl m k i (by omega)
  have last := SATClear.remove x (SATTrial.anchor i) .left j i hj rfl
  rw [show update (SATTrial.anchor i) .left none = empty by funext l; cases l <;> rfl] at last
  have both := pass start (BooleanLink.call (fun b _ => b) path (keeping empty last))
  rw [Bool.true_and]
  exact ⟨_,by unfold price; omega,pass a (TrackProduct.call out (track x) both)⟩

theorem call (pos : 0 < x.players) (i : Nat) (m : Mark x i) (k : Kind) :
    ∃ t ≤ budget B, Call (machine k) i (tape x) t (bit x i k) i (tape x) := by
  obtain ⟨_,ht,path⟩ := check x i m k
  rw [bit]
  cases e : allowed x i k <;> rw [e] at path
  · exact ⟨_,Nat.le_trans ht (Nat.le_add_right ..),fail _ path⟩
  have mem : (⟨i,k⟩ : Entry) ∈ entries x := by
    rw [SATStable.member_iff]
    have mi : i ∈ SATIndex.positions x := by simpa [Mark,SATMarks.marked_iff,Int.ofNat_inj] using m
    exact ⟨mi,by simpa [allowed] using e⟩
  obtain ⟨_,le,v⟩ := SATPrior.call x pos _ mem
  rw [Bool.true_and]
  exact ⟨_,Nat.add_le_add ht le,pass path v⟩

end ATL.Complexity.SATKeep
