import ATL.Complexity.NextDecision

/-! A passive component retains two truth bits per state and a unary
iteration clock while the full predecessor control runs unchanged. -/
namespace ATL.Complexity.FrozenTrack
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)


abbrev width := size 21 RegionBuffer.width
abbrev Cell := Symbol width
abbrev view := plain 21 RegionBuffer.width
def empty : Tape 21 := fun _ => .blank
def shadow (z : Cell) := (read 21 RegionBuffer.width z).1
def active (z : Cell) := (read 21 RegionBuffer.width z).2
def source (z : Cell) := RegionBuffer.src (RegionBuffer.inner (active z))
def freeze (a b fresh : Bool) : Symbol 21 :=
  .work (if fresh then (if a then (if b then 7 else 6) else (if b then 5 else 4))
    else (if a then (if b then 3 else 2) else (if b then 1 else 0)))
def first (z : Symbol 21) := match z with | .work k => k.val.testBit 1 | _ => false
def second (z : Symbol 21) := match z with | .work k => k.val.testBit 0 | _ => false
def fresh (z : Symbol 21) := match z with | .work k => k.val.testBit 2 | _ => false

theorem fields (a b f : Bool) :
    first (freeze a b f) = a ∧ second (freeze a b f) = b ∧ fresh (freeze a b f) = f := by
  cases a <;> cases b <;> cases f <;> decide

def pin (x : GameInput) (i : Nat) (rs : List (Report x.states.val)) :=
  tape (RegionBuffer.mark i RegionBuffer.blank) (RowSelect.clean x rs)

def base (x : GameInput) (rs : List (Report x.states.val)) :=
  tape empty (RegionSweep.layout x rs)

theorem liftCall {n : Nat} {M : Machine n RegionBuffer.width} {u w : Tape RegionBuffer.width}
    {j k : Int} {t : Nat} {b : Bool} (a : Tape 21) (p : Call M j u t b k w) :
    Call (lift view M) j (tape a u) t b k (tape a w) := TrackProduct.call view a p

variable (a : Tape 21)
theorem enter (h : i < N) : Call (lift view BufferTrip.enter) i
    (tape a (RegionSweep.layout x (r :: st))) (i+D+5) true L (tape a (pin x i (r :: st))) :=
  liftCall a (BufferTrip.reach x i r st _ h (RegionBuffer.clean x r st) RegionBuffer.blank)

theorem leave (j : Int) (le : j ≤ i) : Call (lift view BufferTrip.home) j
    (tape a (pin x i (r :: st))) (((i : Int)-j).toNat+1) true i
    (tape a (RegionSweep.layout x (r :: st))) :=
  liftCall a (BufferTrip.back i _ j le RegionBuffer.blank rfl (fun _ => nofun))

theorem src (j : Int) :
    source (tape a (pin x i (r :: st)) j) = RegionTape.layout x (r :: st) j := by
  simp only [source,active,pin,RegionBuffer.inner,tape,unpack]
  exact RegionBuffer.clean x r st j

end ATL.Complexity.FrozenTrack
