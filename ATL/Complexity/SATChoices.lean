import ATL.Complexity.SATRowInterface

/-! A big-endian mask per subset. The first descriptor varies slowest,
exactly as in the list used for local consistency and elimination. -/
namespace ATL.Complexity.SATChoices
open Encoding SATReadRows SATVirtual SATRowInterface

def masks : Nat → List Word
  | 0 => [[]]
  | n+1 => let r := masks n
           r.map (false :: ·) ++ r.map (true :: ·)

def pick {α : Type} : List α → Word → List α
  | a :: xs, b :: bs => if b then a :: pick xs bs else pick xs bs
  | _, _ => []

theorem width {n : Nat} {w : Word} (h : w ∈ masks n) : w.length = n := by
  induction n generalizing w with
  | zero => simp [masks] at h; simp [h]
  | succ n ih =>
    rw [masks] at h
    rcases List.mem_append.mp h with h | h <;>
      obtain ⟨_,m,rfl⟩ := List.mem_map.mp h <;> simp [ih m]

theorem count (n : Nat) : (masks n).length = 2^n := by
  induction n <;> simp_all [masks,Nat.pow_succ,Nat.mul_two]

theorem unique (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    rw [masks,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp (by simp)),List.pairwise_map.mpr (ih.imp (by simp)),?_⟩
    simp

theorem ordered {α : Type} (xs : List α) :
    (masks xs.length).map (pick xs) = subsets xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,masks,List.map_append,List.map_map,List.map_map,subsets,← ih]
    simp [Function.comp_def,pick,List.map_map]

theorem transfer {α β : Type} (f : α → β) (xs : List α) (w : Word) :
    (pick xs w).map f = pick (xs.map f) w := by
  induction xs generalizing w with
  | nil => cases w <;> rfl
  | cons a xs ih =>
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> simp [pick,ih]

def candidates (v : DecisionLink.Tape SATStamp.size) (n : Nat) :=
  let ds := recover v n
  (masks ds.length).map (pick ds)

theorem table (x : FormulaInput) :
    let w := encodeFormula x
    (candidates (output x) w.length).map (List.map (key x)) =
      subsets (expand (output x) w.length) := by
  dsimp only [candidates]
  rw [← ordered (expand _ _),expands,← SATReadRows.closure,List.length_map,List.map_map]
  simp [Function.comp_def,transfer]

theorem size (x : FormulaInput) :
    (candidates (output x) (encodeFormula x).length).length =
      2^(TypeElimination.closure x.tree).length := by
  simp [candidates,SATReadRows.ordered,count,(SATRetain.size x).1]

end ATL.Complexity.SATChoices
