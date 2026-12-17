import ATL.Complexity.SATProfileErase

/-! The two unary arguments are read-only across each complete call.
An independent context track is available to the profile visitor. -/
namespace ATL.Complexity.SATProfileWorkspace
open SATProfileStrip SATProfileBuild SATProfileRepeat TrackProduct DecisionLink

abbrev width (a : Nat) := size a alphabet
variable {a q : Nat} (s : Tape a) (n w : Nat)
def start := joinTape (plain a alphabet) s (input n w)
def atIndex (i : Nat) := joinTape (plain a alphabet) s (output n w i)
def build (a : Nat) := lift (plain a alphabet) SATProfileBuild.machine
def onDigits (a : Nat) (M : Machine q 1) :=
  let inner := lift SATProfileBuild.view (lift SATProfileField.view M)
  lift (plain a alphabet) inner

theorem prepare :
    ∃ t ≤ cost n w, Call (build a) 0 (start s n w) t true 0 (atIndex s n w 0) := by
  obtain ⟨_,ht,p⟩ := SATProfileBuild.call n w
  exact ⟨_,ht,TrackProduct.call _ s p⟩

theorem digits {M : Machine q 1} {i j t : Nat} {b : Bool} {u v : Int}
    (h : Call M u (frame [] [] w (code w n i)) t b v (frame [] [] w (code w n j))) :
    Call (onDigits a M) u (atIndex s n w i) t b v (atIndex s n w j) :=
  TrackProduct.call (plain a alphabet) s (TrackProduct.call SATProfileBuild.view (arg n 0)
    (TrackProduct.call SATProfileField.view (arg w 0) h))

theorem advance (i : Nat) (lt : i < (w+1)^n) :
    ∃ t ≤ 2*(n*(w+1))+5, Call (onDigits a SATProfileCarry.machine) 0 (atIndex s n w i) t
      (decide (i+1 < (w+1)^n)) 0 (atIndex s n w (i+1)) := by
  obtain ⟨_,ht,p⟩ := SATProfileCounter.call [] [] w n i lt
  exact ⟨_,ht,digits s n w p⟩

theorem wrap : atIndex s n w ((w+1)^n) = atIndex s n w 0 := by
  unfold atIndex output
  rw [SATProfileStep.wrap]

theorem release (i : Nat) :
    Call (onDigits a SATProfileErase.machine) 0 (atIndex s n w i) (2*(n*(w+1))+5) true 0
      (start s n w) :=
  TrackProduct.call (plain a alphabet) s (TrackProduct.call SATProfileBuild.view (arg n 0)
    (TrackProduct.call SATProfileField.view (arg w 0) (SATProfileErase.call w n i)))

end ATL.Complexity.SATProfileWorkspace
