import ATL.Complexity.SATAdapterMask

/-! The profile is read-only. Count steps advance both the slot
argument and its doubled width. Rank steps affect only the last track. -/
namespace ATL.Complexity.SATAdapterTracks
open Encoding SATDigitLayout SATProfileRepeat DecisionLink DecisionSeq TrackProduct

abbrev Aux := Tape SATGuardTape.width
def layout (s : Tape 1) (w : Word) (r j : Nat) : Aux :=
  tape (SATAdapterMask.field w) (tape s (args (r+r) 0 r j []))
def owner {q : Nat} (M : Machine q 1) := lift SATGuardTape.ownerView M
def outer {q : Nat} (M : Machine q E) := SATGuardTape.onData (SATDigitQuery.aux M)
def rankOp {q : Nat} (M : Machine q 1) := outer (lift (plain D 1) M)
def countOp {q : Nat} (M : Machine q 1) := outer (wrapJ (lift (plain SATProfileBuild.alphabet 1) M))
def widthOp {q : Nat} (M : Machine q 1) :=
  outer (wrapJ (wrapM (wrapA (lift (plain 1 1) M))))

variable (s : Tape 1) (w : Word) (r j : Nat)
local notation "L" => layout s
local notation "A" => arg
local notation "Z" => SATProfileAppend.ready []

theorem mask {q : Nat} {M : Machine q 1} {v : Word} {t : Nat}
    (h : Call M 0 (SATAdapterMask.field w) t true 0 (SATAdapterMask.field v)) :
    Call (owner M) 0 (L w r j) t true 0 (L v r j) :=
  TrackProduct.call SATGuardTape.ownerView (tape s (args (r+r) 0 r j [])) h

theorem onArgs {q : Nat} {M : Machine q E} {u v : Tape E} {t : Nat}
    (h : Call M 0 u t true 0 v) :
    Call (outer M) 0 (tape (SATAdapterMask.field w) (tape s u)) t true 0
      (tape (SATAdapterMask.field w) (tape s v)) :=
  TrackProduct.call (plain 1 SATDigitLayout.width) (SATAdapterMask.field w)
    (TrackProduct.call (plain 1 E) s h)

def incRank := rankOp SATGuardIndex.inc
def incCount := follow (countOp SATGuardIndex.inc)
  (follow (widthOp SATGuardIndex.inc) (widthOp SATGuardIndex.inc))

theorem rank :
    ∃ t ≤ 2*j+12, Call incRank 0 (L w r j) t true 0 (L w r (j+1)) :=
  ⟨_,by omega,onArgs s w (TrackProduct.call (plain D 1) (middle (r+r) 0 r [])
    (SATGuardIndex.advance j))⟩

theorem wide (k : Nat) :
    Call (widthOp SATGuardIndex.inc) 0 (tape (SATAdapterMask.field w) (tape s (args k 0 r j [])))
      (k+4+(3+(k+1+4))) true 0 (tape (SATAdapterMask.field w) (tape s (args (k+1) 0 r j []))) :=
  onArgs s w (TrackProduct.call alongJ (A j 0) (TrackProduct.call alongM (A r 0)
    (TrackProduct.call SATProfileBuild.view (A 0 0)
      (TrackProduct.call (plain 1 1) Z (SATGuardIndex.advance k)))))

theorem count :
    ∃ t ≤ 10*r+38, Call incCount 0 (L w r j) t true 0 (L w (r+1) j) := by
  have p := onArgs s w (TrackProduct.call alongJ (A j 0)
    (TrackProduct.call (plain SATProfileBuild.alphabet 1) (base (r+r) 0 [])
      (SATGuardIndex.advance r)))
  have q := pass (wide s w (r+1) j (r+r)) (wide s w (r+1) j (r+r+1))
  rw [show r+r+1+1 = r+1+(r+1) by omega] at q
  exact ⟨_,by omega,pass p q⟩

end ATL.Complexity.SATAdapterTracks
