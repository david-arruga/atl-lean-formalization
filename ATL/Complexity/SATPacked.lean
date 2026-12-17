import ATL.Complexity.SATMaskTypes

/-! Decode a membership bit by picking from the retained variants
in order. A missing variant consumes no bit. -/
namespace ATL.Complexity.SATPacked
open Encoding SATCanvas SATVirtual SATChoices SATReadRows

def active (s : Base) (a : Ink) (j : Nat) :=
  pick (variants.filter (rowAt s j)) (SATChunk.unpack (room (s j)) (a j))

def selected (s : Base) (a : Ink) (j : Nat) :=
  (active s a j).map (Entry.mk j)

theorem split {α : Type} (xs ys : List α) (w v : Word) (len : w.length = xs.length) :
    pick (xs ++ ys) (w ++ v) = pick xs w ++ pick ys v := by
  induction xs generalizing w with
  | nil => simp at len; subst w; rfl
  | cons x xs ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      cases b <;> simp [pick,ih w len]

theorem local_eq (s : Base) (a : Ink) (j : Nat) :
    selected s a j = pick (group s j) (SATChunk.unpack (room (s j)) (a j)) :=
  transfer _ _ _

theorem collect (s : Base) (a : Ink) (i n : Nat) :
    (List.range n).flatMap (fun j => selected s a (i+j)) =
      pick ((List.range n).flatMap (fun j => group s (i+j))) (SATCanvas.readMask s a i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have len : (SATChunk.unpack (room (s i)) (a i)).length = (group s i).length := by
      rw [SATChunk.unpack,List.length_take,List.length_map,Nat.min_eq_left (show room (s i) ≤ [SATPins.Key.left,.right,.firstEnd,.secondEnd].length from limit _),
        group,List.length_map]
      rfl
    rw [List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,List.flatMap_map,
      List.flatMap_map,SATCanvas.readMask,Nat.add_zero,SATPacked.split _ _ _ _ len,← local_eq]
    have eq := ih (i+1)
    rw [Int.natCast_add,Int.natCast_one] at eq
    simpa [Nat.add_assoc,Nat.add_comm 1] using congrArg (selected s a i ++ ·) eq

variable (x : FormulaInput)
local notation "B" => List.length (encodeFormula x)

theorem chosen (a : Ink) :
    (List.range B).flatMap (selected (output x) a) =
      pick (SATRetain.representatives x) (SATCanvas.readMask (output x) a (-2) (B+2)) := by
  have h := collect (output x) a 0 B
  simp only [Nat.zero_add,Int.natCast_zero] at h
  rw [SATCanvas.readMask,SATCanvas.readMask,SATSpan.empty x _ (by decide),SATSpan.empty x _ (by decide),
    ← SATReadRows.ordered]
  exact h

theorem legal {a : Ink} {j : Nat} {k : Kind} (h : k ∈ active (output x) a j) :
    SATSite.Mark x j ∧ k ∈ kinds (source x j) := by
  have sub {α : Type} (xs : List α) (w : Word) : pick xs w ⊆ xs := by
    induction xs generalizing w with
    | nil => cases w <;> simp [pick]
    | cons b xs ih =>
      cases w with
      | nil => simp [pick]
      | cons c w =>
        cases c <;> simp only [pick,if_true,Bool.false_eq_true,if_false] <;>
          have := ih w <;> grind
  have keep := (List.mem_filter.mp (sub _ _ h)).2
  rw [bit] at keep
  split at keep
  · rename_i m
    exact ⟨(SATMarks.marked_iff x j).mpr ⟨j,m,rfl⟩,by
      simpa [SATKeep.allowed] using (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp keep).1).2⟩
  · contradiction

end ATL.Complexity.SATPacked
