import ATL.Complexity.SATAdapterTracks

/-! Initialize four unary zero arguments on blank tracks. The profile
itself remains available before setup and after final erasure. -/
namespace ATL.Complexity.SATAdapterBoot
open SATAdapterTracks SATDigitLayout SATProfileRepeat DecisionLink DecisionSeq TrackProduct

def seed := follow (SATProfileAppend.machine SATProfileStrip.sep)
  (SATProfileAppend.machine SATProfileStrip.sep)
def beginArgs := follow (widthOp seed) (follow (SATGuardTape.cursor seed)
  (follow (countOp seed) (rankOp seed)))
def finishArgs := follow (rankOp SATProfileErase.machine)
  (follow (countOp SATProfileErase.machine) (follow (SATGuardTape.cursor SATProfileErase.machine)
    (widthOp SATProfileErase.machine)))
local notation "Z" => SATProfileAppend.ready []
local notation "A" => arg
def bare (s : Tape 1) : Aux := tape (SATAdapterMask.field [])
  (tape s (tape (tape (tape (tape Z Z) Z) Z) Z))

theorem start : Call seed 0 Z 8 true 0 (A 0 0) :=
  pass SATSizeTrack.begin_call (SATSizeTrack.finish 0)

variable (s : Tape 1)

theorem init : Call beginArgs 0 (bare s) 32 true 0 (layout s [] 0 0) := by
  have p := onArgs s [] (TrackProduct.call alongJ Z (TrackProduct.call alongM Z
    (TrackProduct.call SATProfileBuild.view Z (TrackProduct.call (plain 1 1) Z start))))
  have q := onArgs s [] (TrackProduct.call alongJ Z (TrackProduct.call alongM Z
    (TrackProduct.call (plain SATProfileField.small 1) (SATProfileField.ready [] 0) start)))
  have u := onArgs s [] (TrackProduct.call alongJ Z
    (TrackProduct.call (plain SATProfileBuild.alphabet 1) (base 0 0 []) start))
  have v := onArgs s [] (TrackProduct.call (plain D 1) (middle 0 0 0 []) start)
  exact pass p (pass q (pass u v))

theorem erase (r j : Nat) :
    ∃ t ≤ 6*r+2*j+28, Call finishArgs 0 (layout s [] r j) t true 0 (bare s) := by
  have h (k : Nat) : Call SATProfileErase.machine 0 (A k 0) (2*k+7) true 0 Z := by
    have e := SATProfileErase.call k 1 0
    rw [Nat.one_mul,show 2*(k+1)+5 = 2*k+7 by omega] at e
    exact e
  have p := onArgs s [] (TrackProduct.call (plain D 1) (middle (r+r) 0 r []) (h j))
  have q := onArgs s [] (TrackProduct.call alongJ Z
    (TrackProduct.call (plain SATProfileBuild.alphabet 1) (base (r+r) 0 []) (h r)))
  have u := onArgs s [] (TrackProduct.call alongJ Z (TrackProduct.call alongM Z
    (TrackProduct.call (plain SATProfileField.small 1) (SATProfileField.ready [] (r+r)) (h 0))))
  have v := onArgs s [] (TrackProduct.call alongJ Z (TrackProduct.call alongM Z
    (TrackProduct.call SATProfileBuild.view Z (TrackProduct.call (plain 1 1) Z (h (r+r))))))
  exact ⟨_,by omega,pass p (pass q (pass u v))⟩

end ATL.Complexity.SATAdapterBoot
