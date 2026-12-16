import ATL.Complexity.RegionBuffer

/-! Enter the top frame from the opcode and rewind to the pinned
address. Both calls leave the persistent and selection tracks untouched. -/
namespace ATL.Complexity.BufferTrip
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion RegionBuffer
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

variable (u : Vector Bool x.states.val) (v : Inner)
local notation "S" => suffix x r st u

def enter : Machine 4 width where
  start := 0
  answer p := if p == 3 then some true else none
  transition p z :=
    let y := inner z
    if p == 0 then ⟨1,pack pin y,.left⟩
    else if p == 1 then ⟨if src y == .blank then 2 else 1,z,.left⟩
    else if src y == .blank then ⟨3,z,.right⟩ else ⟨2,z,.left⟩

def home : Machine 2 width where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := if ink z == pin then ⟨1,pack (.blank : Symbol 1) (inner z),.stay⟩
    else ⟨0,z,.right⟩

theorem reach (h : i < N) (hv : On x r st v) (a : Tape 1) :
    Call enter i (tape a v) (i+D+5) true L (tape (mark i a) v) := by
  let w := tape (mark i a) v
  have g : Path enter ⟨0,i,tape a v⟩ 1 ⟨1,(i : Int)-1,w⟩ := by
    apply write (m := .left) rfl
    · simp [enter,inner,w,tape,unpack,mark]
    · intro k ne; simp [w,tape,mark,ne]
  have z : Path enter ⟨1,(i : Int)-1,w⟩ (((i : Int)-1- -3).toNat) ⟨1,-3,w⟩ := by
    apply descend _ _ (by omega) rfl
    intro k l f
    simp [enter,w,inner,tape,unpack,hv k,ReportSource.dense x r st k l (by omega)]
  have y : Path enter ⟨1,-3,w⟩ 1 ⟨2,-4,w⟩ := by
    apply InputCursor.unchanged (m := .left) rfl rfl
    simp [enter,w,inner,tape,unpack,hv (-3),ReportSource.delimiter]
  have l := ReportSource.gap x r st
  have d : Path enter ⟨2,-4,w⟩ ((-4-(L-1)).toNat) ⟨2,L-1,w⟩ := by
    apply descend _ _ (by omega) rfl
    intro k a b
    have ne : RegionTape.layout x (r :: st) k ≠ .blank :=
      CellSweep.occupied _ _ _ (show L ≤ k by omega) (by omega)
    simp [enter,w,inner,tape,unpack,hv k,ne]
  have f := InputCursor.unchanged (M := enter) (s := w) (i := L-1)
    (p := 2) (q := 3) (m := .right) rfl rfl
    (by simp [enter,w,inner,tape,unpack,hv (L-1),ReportSource.vacant])
  rw [show L-1+Motion.right.offset = L by simp [Motion.offset]] at f
  rw [show i+D+5 = 1+((i : Int)-1- -3).toNat+1+(-4-(L-1)).toNat+1 by
    unfold ReportSource.start RegionTape.origin; omega]
  exact ⟨3,join (join (join (join g z) y) d) f,rfl⟩

theorem back (j : Int) (le : j ≤ i) (a : Tape 1)
    (clear : a i = .blank) (safe : ∀ k, a k ≠ pin) :
    Call home j (tape (mark i a) v) (((i : Int)-j).toNat+1) true i (tape a v) := by
  let w := tape (mark i a) v
  have g : Path home ⟨0,j,w⟩ (((i : Int)-j).toNat) ⟨0,i,w⟩ := by
    apply ascend _ _ le rfl
    intro k _ h
    simp [home,w,ink,tape,unpack,mark,show k ≠ i by omega,safe]
  have f : Path home ⟨0,i,w⟩ 1 ⟨1,(i : Int)+Motion.stay.offset,tape a v⟩ := by
    apply write rfl
    · simp [home,ink,inner,tape,unpack,w,mark,clear]
    · intro k ne; simp [w,tape,mark,ne]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at f
  exact ⟨1,join g f,rfl⟩

end ATL.Complexity.BufferTrip
