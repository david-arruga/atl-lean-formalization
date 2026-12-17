import ATL.Complexity.SATRegisterOwner

/-! The first mark after the constructor tag ends its coalition field.
A query at the one-past index is legal and reports exhaustion. -/
namespace ATL.Complexity.SATPlayerBoundary
open Encoding SATCanvas SATPins SATRegisterTape SATRegisterEqual SATRegisterAddress
open SATSlotLogic SATSlotCoverage SATSlotSite DecisionLink

def unmarked : Machine 3 alphabet where
  start := 0
  answer q := if q == 0 then none else some (q == 1)
  transition _ z := ⟨if (BitTrack.read (get z).2).1 then 2 else 1,z,.stay⟩
def more := SATRegisterBit.query unmarked

variable (x : FormulaInput) (a b : Ink)
local notation "B" => List.length (encodeFormula x)

theorem probe (p : Pins) (l : Nat) :
    Call (liftPins unmarked) l (SATRegisterTape.tape x a b p) 1
      (!(BitTrack.read (SATIndex.result x l)).1) l (SATRegisterTape.tape x a b p) := by
  apply lift_call
  have v := InputCursor.unchanged (M := unmarked) (i := l)
    (s := store p (SATIndex.result x)) (p := 0)
    (q := if (BitTrack.read (SATIndex.result x l)).1 then 2 else 1) (m := .stay)
    rfl rfl (by simp only [unmarked,SATPins.get,store,TrackProduct.tape,TrackProduct.unpack])
  rw [Motion.offset,Int.add_zero] at v
  exact ⟨_,v,by cases (BitTrack.read (SATIndex.result x l)).1 <;> rfl⟩

variable {j : Index x} {i : Nat} {g : Bool}

theorem end_lt (h : Address x j i g) : i+3+x.players < B := by
  obtain ⟨_,_,_,_,_,gap⟩ := site x i g h.enabled
  obtain ⟨_,_⟩ := SATLocate.bounds x _ gap.2.1
  omega

theorem call (h : Address x j i g) (k : Nat) (le : k ≤ x.players) :
    Runs more i (input x a b k) (decide (k < x.players)) (SATRegisterBit.clock B) := by
  obtain ⟨_,_,_,_,_,gap⟩ := site x i g h.enabled
  have z := end_lt x h
  have eq : (!(BitTrack.read (SATIndex.result x (i+3+k : Nat))).1) = decide (k < x.players) := by
    by_cases lt : k < x.players
    · have e := gap.2.2 (i+3+k) (by omega) (by omega)
      unfold SATSite.Mark at e
      simp only [Bool.eq_false_iff.mpr e,lt,decide_true,Bool.not_false]
    · have e := gap.2.1
      unfold SATSite.Mark at e
      rw [show i+3+k = i+(3+x.players) by omega,e,decide_eq_false lt]
      rfl
  rw [← eq]
  exact SATRegisterBit.query_call x a b unmarked i k (by omega) _ (fun p => probe x a b p _)

end ATL.Complexity.SATPlayerBoundary
