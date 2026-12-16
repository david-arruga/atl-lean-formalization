import ATL.Complexity.RegionNext

/-! Lift the existing indexed controls with the new components blank.
The physical order of these components agrees with RegionSweep.layout. -/
namespace ATL.Complexity.RegionLift
open Encoding DecisionLink TickPath TrackProduct RegionBuffer

def base : View QueryTransport.total 45 where
  put y x := @pack 45 QueryTransport.total x y
  get z := (read 45 QueryTransport.total z).swap
  law x y := by simp [unpack]

abbrev mid := plain 0 PinEntry.alphabet
abbrev top := plain 1 ReturnPins.width

def wrap (s : Tape 45) : Tape RegionBuffer.width :=
  tape blank (tape ReturnPins.emptyPin (tape s (fun _ => (.blank : Symbol QueryTransport.total))))

variable {n : Nat}
abbrev lift (M : Machine n 45) := TrackProduct.lift top
  (TrackProduct.lift mid (@TrackProduct.lift QueryTransport.total 45 n base M))

theorem call {M : Machine n 45} {s v : Tape 45} {i j : Int} {t : Nat} {b : Bool}
    (p : Call M i s t b j v) : Call (lift M) i (wrap s) t b j (wrap v) := by
  have g := TrackProduct.call base (fun _ => .blank) p
  have h := TrackProduct.call mid ReturnPins.emptyPin g
  exact TrackProduct.call top blank h

theorem layout (x : GameInput) (st : List (RegionPass.Report x.states.val)) :
    wrap (IndexedAtom.layoutAt x st) = RegionSweep.layout x st := rfl

def encode (z : Symbol 45) : Big :=
  pack (.blank : Symbol 1) (pack (.blank : Symbol 0)
    (@pack 45 QueryTransport.total z .blank))

theorem point (s : Tape 45) (j : Int) : wrap s j = encode (s j) := rfl

theorem notBlank (b : Bool) : encode (.input b) ≠ .blank := by
  cases b <;> decide

end ATL.Complexity.RegionLift
