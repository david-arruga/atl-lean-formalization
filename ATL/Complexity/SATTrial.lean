import ATL.Complexity.SATTracks

/-! Compare the selected occurrence with the one under the head.
Restore the selected flag and the current cursor on either outcome. -/
namespace ATL.Complexity.SATTrial
open Encoding SATPins SATTracks SATSeek SATLocate DecisionLink DecisionSeq

def anchor (i : Nat) := update empty .left (some i)
def candidate (j : Nat) := update empty .right (some j)

abbrev selectPair := follow (keep (write .right true .stay))
  (follow (work (write .right true .stay))
    (follow (keep (seek .left)) (work (write .left true .stay))))

abbrev cleanup := keep (SATClear.erase .right)
abbrev machine := BooleanLink.machine (fun b _ => !b)
  (follow selectPair (work SATCompare.machine)) cleanup

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

theorem put (p : Pins) (k : Key) (i : Nat) (h : p k = none) :
    Call (write k true .stay) i (store p s) 1 true i (store (update p k (some i)) s) := by
  have a := SATPins.change p s i k true .stay (.inl h)
  simpa only [Motion.offset,Int.add_zero,if_true] using a

theorem select (i j : Nat) (hj : j ≤ B) :
    let p := starts i j
    Call selectPair j (box (anchor i) empty s) (1+(1+((j+6+i+1)+1))) true i
      (box p p s) := by
  have a := put x (anchor i) .right j rfl
  have b := put x empty .right j rfl
  have c := find x (starts i j) .left j i hj rfl
  have d := put x (candidate j) .left i rfl
  rw [show update (anchor i) .right (some j) = starts i j by funext l; cases l <;> rfl] at a
  rw [show update (candidate j) .left (some i) = starts i j by funext l; cases l <;> rfl] at d
  exact pass (keeping empty a) (pass (working (starts i j) b)
    (pass (keeping (candidate j) c) (working (starts i j) d)))

def budget (n : Nat) := SATCompare.budget n + 4*n + 18

def item (i : Nat) := SATIntervals.inspect x.players x.atoms (encodeFormula x) i

theorem trial (pos : 0 < x.players) (i j : Nat)
    (mi : (BitTrack.read (s i)).1 = true) (mj : (BitTrack.read (s j)).1 = true) :
    let v := box (anchor i) empty s
    ∃ t ≤ budget B, Call machine j v t (!(item x i == item x j)) j v := by
  obtain ⟨li,hi⟩ := bounds x i mi
  obtain ⟨lj,hj⟩ := bounds x j mj
  obtain ⟨t,le,path⟩ := SATCompare.call x pos i i j (by omega) mi mj
  have go := pass (select x i j (by omega)) (working (starts i j) path)
  have last := SATClear.remove x (starts i j) .right (endpoint x j) j hj rfl
  rw [show update (starts i j) .right none = anchor i by funext l; cases l <;> rfl] at last
  have both := BooleanLink.call (fun b _ => !b) go (keeping empty last)
  exact ⟨_,by unfold budget; omega,both⟩

end ATL.Complexity.SATTrial
