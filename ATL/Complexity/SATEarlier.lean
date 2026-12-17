import ATL.Complexity.SATTrial

/-! Inspect earlier constructor starts in descending order. The first
iteration skips the selected occurrence itself. A match stops the search. -/
namespace ATL.Complexity.SATEarlier
open Encoding SATPins SATTracks SATTrial DecisionLink RemainingMarks

def branch (skip : Bool) :=
  if skip then { SATTrial.machine with answer := fun _ => some true } else SATTrial.machine

abbrev checker := PaintLink.choose branch (keep (SATPair.probe (has .left)))
abbrev prev := work (TrackProduct.lift (TrackProduct.plain 16 21) PreviousMark.machine)
abbrev machine := DecisionCycle.loop checker prev

def cost (n : Nat) := SATTrial.budget n + n + 7

variable (x : FormulaInput)
local notation "s" => SATIndex.result x
local notation "B" => List.length (encodeFormula x)

def different (i j : Nat) := !(item x i == item x j)
def check (i j : Nat) := (i == j) || different x i j
def bank (i : Nat) := box (anchor i) empty s

theorem inspect (pos : 0 < x.players) (i j : Nat)
    (mi : (BitTrack.read (s i)).1 = true) (mj : (BitTrack.read (s j)).1 = true) :
    ∃ t ≤ 1 + SATTrial.budget B,
      Call checker j (bank x i) t (check x i j) j (bank x i) := by
  have a := keeping empty (SATPair.test (has .left) (store (anchor i) s) j)
  simp only [flag,anchor,update,ite_true,Option.some_beq_some] at a
  by_cases eq : i = j
  · subst j
    rw [beq_self_eq_true] at a
    have skip : Call (branch true) i (bank x i) 0 true i (bank x i) :=
      ⟨_,.refl _,rfl⟩
    rw [check,beq_self_eq_true,Bool.true_or]
    exact ⟨_,Nat.add_le_add_left (Nat.zero_le _) _,PaintLink.call branch a skip⟩
  · obtain ⟨t,le,path⟩ := trial x pos i j mi mj
    have ne : (i == j) = false := by simp [eq]
    rw [ne] at a
    rw [check,ne,Bool.false_or]
    exact ⟨_,Nat.add_le_add_left le _,PaintLink.call branch a path⟩

theorem previous (i : Nat) {j l : Int} {t : Nat} {b : Bool}
    (h : Call PreviousMark.machine j s t b l s) :
    Call prev j (bank x i) t b l (bank x i) :=
  working (anchor i) (TrackProduct.call (TrackProduct.plain 16 21) (tags empty) h)

theorem search (pos : 0 < x.players) (i : Nat) (mi : (BitTrack.read (s i)).1 = true)
    (js : List Nat) (j : Nat) (le : j ≤ i) (mj : (BitTrack.read (s j)).1 = true)
    (h : Pending s j js) :
    ∃ t ≤ (js.length+1)*cost B, ∃ l : Int, -3 ≤ l ∧ l ≤ j ∧
      Call machine j (bank x i) t (check x i j && js.all (different x i)) l (bank x i) := by
  induction js generalizing j with
  | nil | cons k ks ih =>
    obtain ⟨u,hu,read⟩ := inspect x pos i j mi mj
    obtain ⟨li,hi⟩ := SATLocate.bounds x i mi
    rw [Nat.succ_mul]
    cases c : check x i j with
    | false =>
      rw [c] at read
      exact ⟨_,by unfold cost; omega,j,by omega,by omega,DecisionCycle.reject prev read⟩
    | true =>
      rw [c] at read
      rw [Bool.true_and]
      first
      | exact ⟨_,by unfold cost; omega,-3,by omega,by omega,
          DecisionCycle.done read (previous x i (done h))⟩
      | obtain ⟨move,tail,lt⟩ := RemainingMarks.step h
        have mk := (h.exactMarks k (by omega) (by omega)).mpr ⟨k,by simp,rfl⟩
        obtain ⟨v,hv,l,lo,up,path⟩ := ih k (by omega) mk tail
        rw [check,show (i == k) = false by simp; omega,Bool.false_or] at path
        rw [List.all_cons]
        refine ⟨_,?_,l,lo,by omega,DecisionCycle.again read (previous x i move) path⟩
        rw [List.length_cons]
        unfold cost at hv ⊢
        omega

end ATL.Complexity.SATEarlier
