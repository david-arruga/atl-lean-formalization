import ATL.Complexity.GuardProjection

/-! The second frame starts exactly where the contracted stack will start.
Reach it without a size counter by crossing one separator. -/
namespace ATL.Complexity.TargetFrame
open Encoding RegionPass DecisionLink TickPath TrackProduct TransportMotion
variable (x : GameInput) (i : Nat) (r : Report x.states.val) (st : List (Report x.states.val))
local notation "Q" => x.states.val
local notation "L" => ReportSource.start x r st
local notation "D" => List.length (RegionTape.cells (r :: st))
local notation "N" => List.length (encodeGame x)

open FrozenTrack FrozenMap
variable (t : Report x.states.val)
local notation "J" => ReportSource.start x r (t :: st)
local notation "V" => pin x i (r :: t :: st)
local notation "W" => tape empty (V)
local notation "B" => ReportSource.start x t st
local notation "M" => List.length (RegionTape.cells (r :: t :: st))

theorem offset : J+Q+1 = B := by
  unfold ReportSource.start RegionTape.origin
  rw [ReportSource.size]
  omega

theorem suffix (j : Int) (le : B ≤ j) :
    RegionTape.layout x (r :: t :: st) j = RegionTape.layout x (t :: st) j := by
  rw [RegionTape.layout,RegionTape.cells,← List.singleton_append,← List.append_assoc,
    RegionTape.push]
  apply RegionTape.outside
  right
  have e := offset x r st t
  rw [ReportSource.start,RegionTape.cells,← List.singleton_append,← List.append_assoc] at e
  rw [List.length_append,List.length_singleton,show (TapeView.raw 21 r.bits.toList).length = Q by simp [TapeView.raw]]
  omega

def skip : Machine 2 width where
  start := 0
  answer p := if p == 1 then some true else none
  transition _ z := ⟨if source z == RegionTape.sep then 1 else 0,z,.right⟩

theorem cross : Call skip J W (Q+1) true B W := by
  have a : Path skip ⟨0,J,W⟩ Q ⟨0,J+Q,W⟩ := by
    apply TransportMotion.right J Q rfl
    intro k l u
    let j := (k-J).toNat
    have d : j < Q := by unfold j; omega
    rw [← show J+j = k by unfold j; omega]
    simp only [skip,src,ReportSource.bit x r (t :: st) j d]; rfl
  refine ⟨1,join a ?_,rfl⟩
  rw [← offset x r st t]
  apply InputCursor.unchanged (m := .right) rfl rfl
  simp [skip,src,ReportSource.separator]

end ATL.Complexity.TargetFrame
