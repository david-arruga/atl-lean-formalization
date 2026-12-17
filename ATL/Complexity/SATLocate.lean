import ATL.Complexity.SATClear

/-! Locate both exclusive ends from two supplied starts. The projected
endpoint machine cannot overwrite a flag, even during temporary bank use. -/
namespace ATL.Complexity.SATLocate
open SATPins SATSeek DecisionLink DecisionSeq Encoding SATIndex

def starts (i j : Nat) : Pins
  | .left => some i
  | .right => some j
  | _ => none

abbrev reader := TrackProduct.lift (TrackProduct.plain 16 21) SATEnd.machine
abbrev locate (k l : Key) := follow (seek k) (follow reader (write l true .stay))
abbrev machine := follow (locate .left .firstEnd)
  (follow (locate .right .secondEnd) (seek .left))

def cost (n : Nat) := 2*n+8+SATEnd.budget n
def budget (n : Nat) := cost n + (cost n + (2*n+7))

variable (x : FormulaInput)
local notation "s" => result x
local notation "B" => List.length (encodeFormula x)

def endpoint (i : Nat) := SATIntervals.stop x.players x.atoms (encodeFormula x) i

theorem bounds (i : Nat) (m : (BitTrack.read (s i)).1 = true) :
    i < endpoint x i ∧ endpoint x i ≤ B := by
  obtain ⟨_,_,h,_⟩ := SATIntervals.marked x i m
  have a := SATIntervals.exact_slice h
  exact ⟨a.1,a.2.1⟩

theorem one (pos : 0 < x.players) (p : Pins) (k l : Key) (u i : Nat)
    (hu : u ≤ B) (start : p k = some i) (free : p l = none)
    (m : (BitTrack.read (s i)).1 = true) :
    ∃ t ≤ cost B, Call (locate k l) u (store p s) t true (endpoint x i)
      (store (update p l (some (endpoint x i))) s) := by
  obtain ⟨t,le,path⟩ := SATEnd.call x pos i m
  have scan : Call reader i (store p s) t true (endpoint x i) (store p s) :=
    TrackProduct.call (TrackProduct.plain 16 21) (tags p) path
  have set := SATPins.change p s (endpoint x i) l true .stay (.inl free)
  simp only [Motion.offset,Int.add_zero,if_true] at set
  have run := pass (find x p k u i hu start) (pass scan set)
  obtain ⟨lt,cap⟩ := bounds x i m
  exact ⟨_,by unfold cost; omega,run⟩

theorem both (pos : 0 < x.players) (u i j : Nat) (hu : u ≤ B)
    (mi : (BitTrack.read (s i)).1 = true) (mj : (BitTrack.read (s j)).1 = true) :
    ∃ t ≤ budget B, Call machine u (store (starts i j) s) t true i
      (store (SATPair.pair i j (endpoint x i) (endpoint x j)) s) := by
  let p := update (starts i j) .firstEnd (some (endpoint x i))
  let q := update p .secondEnd (some (endpoint x j))
  obtain ⟨li,hi⟩ := bounds x i mi
  obtain ⟨_,hj⟩ := bounds x j mj
  obtain ⟨t,le,a⟩ := one x pos (starts i j) .left .firstEnd u i hu rfl rfl mi
  obtain ⟨v,lv,b⟩ := one x pos p .right .secondEnd (endpoint x i) j hi rfl rfl mj
  have c := find x q .left (endpoint x j) i hj rfl
  have eq : SATPair.pair i j (endpoint x i) (endpoint x j) = q := by
    funext k
    cases k <;> rfl
  rw [eq]
  exact ⟨_,by unfold budget; omega,pass a (pass b c)⟩

end ATL.Complexity.SATLocate
