import ATL.Complexity.RegionSweep

/-! The two layouts differ only inside the top frame's q data cells.
The replacement can keep the row mark at every address. -/
namespace ATL.Complexity.RegionSwap
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (u : Vector Bool x.states.val) (v : Inner)
local notation "S" => suffix x r st u

variable (t : Report x.states.val)
local notation "A" => RowSelect.clean x (r :: st)
local notation "B" => RowSelect.clean x (t :: st)

theorem origin : ReportSource.start x t st = L := by
  simp [ReportSource.start,RegionTape.origin,RegionTape.length]

theorem outside (j : Int) (h : j < L ∨ L+Q ≤ j) :
    RegionTape.layout x (t :: st) j = RegionTape.layout x (r :: st) j := by
  have e (b : Report Q) :
      RegionTape.layout x (b :: st) j =
        RegionTape.store (ProgramIndex.result x) (RegionTape.sep :: RegionTape.cells st) j := by
    rw [RegionTape.layout,RegionTape.cells,RegionTape.push]
    apply RegionTape.outside
    have d := origin x r st b
    rw [ReportSource.start,RegionTape.cells] at d
    rw [d]; simpa [TapeView.raw] using h
  rw [e,e]

theorem same (j : Int) (h : j < L ∨ L+Q ≤ j) : B j = A j := by
  simp only [RowSelect.clean,WorkReset.clean,tape,IndexedAtom.layoutAt,RowTrack.tape,
    outside x r st t j h]

def mix (n : Nat) : Inner := fun j => if j < L+n then B j else A j

theorem before : mix x r st t 0 = A := by
  funext j
  unfold mix
  split
  · exact same x r st t j (.inl (by omega))
  · rfl

theorem after : mix x r st t Q = B := by
  funext j
  unfold mix
  split
  · rfl
  · exact (same x r st t j (.inr (by omega))).symm

def replace (y : Symbol ReturnPins.width) (b : Bool) : Symbol ReturnPins.width :=
  let w := (read 0 PinEntry.alphabet y).2
  let row := (RowTrack.read (read 45 QueryTransport.total w).1).1
  pack (.blank : Symbol 0) (pack (RowTrack.pack row (.input b)) (.blank : Symbol QueryTransport.total))

theorem replaceAt (n : Nat) (lt : n < Q) :
    replace (A (L+n)) t.bits[n] = B (L+n) := by
  have e := ReportSource.bit x t st n lt
  rw [origin x r st t] at e
  simp only [replace,RowSelect.clean,WorkReset.clean,tape,IndexedAtom.layoutAt,
    RowTrack.tape,unpack,RowTrack.unpack,e,ReturnPins.emptyPin,atS]

end ATL.Complexity.RegionSwap
