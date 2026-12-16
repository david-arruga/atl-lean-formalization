import ATL.Complexity.BoundaryPositions

/-! Move right to the first qualifying cell and update its auxiliary
component. Stopping in place allows consecutive boundaries to coincide. -/
namespace ATL.Complexity.BoundaryWalk
open Encoding DecisionLink TickPath TrackProduct TransportMotion RegionPass
  PinEntry QueryTransport QueryView BoundaryBoard
variable (x : GameInput) (s : Fin x.states.val) (i : Nat) (st : List (Report x.states.val))
local notation "A" => WordAddress.start x s
local notation "B" => FieldDirectory.finish (GameStream.row true x s)
local notation "H" => ReadoutPrefix.pos x
local notation "R" => ReadoutPrefix.limit x
local notation "N" => List.length (encodeGame x)
local notation "G" => WindowAddress.base x s

open BoundaryPositions
abbrev Test := Symbol alphabet → Bool
abbrev Edit := FieldCell.Aux → FieldCell.Aux
def seek (test : Test) (f : Edit) : Machine 2 alphabet where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := if test z then ⟨1,paint z (f (ink z)) (sign z) (scratch z),.stay⟩
    else ⟨0,z,.right⟩

def done : Machine 2 alphabet where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := if scratch z == .input true then ⟨1,paint z (ink z) (sign z) .blank,.stay⟩
    else ⟨0,z,.right⟩

variable (a : Layer) (m : Tape 3)
local notation "V" => work x st a m (ret i)

theorem run (test : Test) (f : Edit) (l u : Nat) (le : l ≤ u)
    (miss : ∀ j : Int, l ≤ j → j < u → test (V j) = false) (hit : test (V u) = true) :
    Call (seek test f) l V (u-l+1) true u (work x st (patch a u f) m (ret i)) := by
  have p : Path (seek test f) ⟨0,l,V⟩ ((u : Int)-l).toNat ⟨0,u,V⟩ := by
    apply ascend _ _ (by omega) rfl
    intro j h g
    simp [seek,miss j h g]
  have z : Path (seek test f) ⟨0,u,V⟩ 1
      ⟨1,(u : Int)+Motion.stay.offset,work x st (patch a u f) m (ret i)⟩ := by
    apply writeAt _ _ _ _ _ _ _ _ _ rfl
    · obtain ⟨b,c,d,_⟩ := projections x st a m (ret i) u
      simp [seek,hit,b,c,d,patch]
    · intro k ne; simp [patch,ne]
  rw [show (u : Int)+Motion.stay.offset = u by simp [Motion.offset]] at z
  rw [show ((u : Int)-l).toNat = u-l by omega] at p
  exact ⟨1,join p z,rfl⟩

theorem finish (l : Nat) (le : l ≤ i) :
    Call done l V (i-l+1) true i (work x st a m blank) := by
  have p : Path done ⟨0,l,V⟩ ((i : Int)-l).toNat ⟨0,i,V⟩ := by
    apply ascend _ _ (by omega) rfl
    intro j _ u
    simp [done,(projections x st a m (ret i) j).2.2.1]
    simp [ret,change,show j ≠ i by omega,blank]
  have z : Path done ⟨0,i,V⟩ 1 ⟨1,(i : Int)+Motion.stay.offset,work x st a m blank⟩ := by
    apply writeAt _ _ _ _ _ _ _ _ _ rfl
    · obtain ⟨b,c,d,_⟩ := projections x st a m (ret i) i
      simp [done,b,c,d,blank]
      simp [ret,change]
    · intro k ne; simp [ret,change,ne]
  rw [show (i : Int)+Motion.stay.offset = i by simp [Motion.offset]] at z
  rw [show ((i : Int)-l).toNat = i-l by omega] at p
  exact ⟨1,join p z,rfl⟩

def save (b : Bool) : Edit := fun a => { a with saved := some b }
def start : Edit := fun a => { a with tag := .first }
def last : Edit := fun a => { a with tag := .last, out := some true }
def stop (z : Symbol alphabet) := sign z == MenuCarry.stopCell

def header := patch (patch empty H (save false)) R (save true)
def tagged := patch (patch (header x) A start) B last

theorem pins (h : i ∈ ProgramIndex.startsAt x) (r : Report x.states.val) :
    tagged x s = ReportShuttle.aux x s r := by
  obtain ⟨p,l,u,g,_⟩ := order x s i h
  funext j
  simp only [tagged,header,patch,empty,zero,start,last,save,ReportShuttle.aux,DistanceStream.input,
    DistanceTape.view,FieldCell.tape,FieldCell.unpack,DistanceStream.tags,DistanceTape.pair,
    DistanceTape.fixed,Option.some.injEq]
  by_cases y : j = B
  · simp [y,show (B : Int) ≠ A by omega,show (B : Int) ≠ H by omega,show (B : Int) ≠ R by omega]
  by_cases z : j = A
  · simp [z,show (B : Int) ≠ A by omega,show (A : Int) ≠ B by omega,show (A : Int) ≠ H by omega,show (A : Int) ≠ R by omega]
  simp only [if_neg y,if_neg z,if_neg (Ne.symm y)]
  split <;> (try split) <;> rfl

end ATL.Complexity.BoundaryWalk
