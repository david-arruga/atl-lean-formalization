import ATL.Complexity.SATRowScan

/-! Exact list agreement with type elimination. Each candidate is a
mask. The retained masks encode precisely the locally consistent rows. -/
namespace ATL.Complexity.SATCandidateTable
open Encoding SATChoices SATRowScan SATObligation SATIntervals TypeElimination

def rules (k p : Nat) (d : Domain) := d.map (compile k p)
def keep (k p : Nat) (d : Domain) (w : Word) := valid (rules k p d) (pick d w)
def survivors (k p : Nat) (d : Domain) := (masks d.length).filter (keep k p d)
def rows (k p : Nat) (d : Domain) := (survivors k p d).map (pick d)

theorem filtered (k p : Nat) (d : Domain) :
    rows k p d = (subsets d).filter (valid (rules k p d)) := by
  rw [rows,survivors,← SATChoices.ordered,List.filter_map]
  rfl

theorem subsets_map {α β : Type} (f : α → β) (xs : List α) :
    subsets (xs.map f) = (subsets xs).map (List.map f) := by
  rw [← SATChoices.ordered,← SATChoices.ordered xs,List.length_map,List.map_map]
  simp [Function.comp_def,transfer]

theorem exact_rows {k p : Nat} (root : InputFormula k p) :
    rows k p ((closure root).map payload) = (types root).map (List.map payload) := by
  rw [filtered,subsets_map,List.filter_map,types]
  congr 1
  apply List.filter_congr
  intro row _
  apply Bool.eq_iff_iff.mpr
  simp [valid,rules,List.all_eq_true,consistent]

def work (d : Domain) (rs : List Rule) (ws : List Word) :=
  ws.flatMap (fun w => checks rs (pick d w))

theorem narrow (d : Domain) (w : Word) : (pick d w).length ≤ d.length := by
  induction d generalizing w with
  | nil => cases w <;> simp [pick]
  | cons a xs ih =>
    cases w with
    | nil => simp [pick]
    | cons b bs => cases b <;> simp [pick] <;> have := ih bs <;> omega

theorem comparisons (k p : Nat) (d : Domain) (ws : List Word) :
    (work d (rules k p d) ws).length ≤ ws.length*(4*d.length*d.length) := by
  induction ws with
  | nil => simp [work]
  | cons w ws ih =>
    have h := Nat.le_trans (per_row (rules k p d) (pick d w))
      (Nat.mul_le_mul_left _ (narrow d w))
    rw [rules,List.length_map] at h
    change (checks (rules k p d) (pick d w) ++ work d (rules k p d) ws).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul ws.length,Nat.add_comm]
    exact Nat.add_le_add ih h

theorem total (k p : Nat) (d : Domain) :
    (work d (rules k p d) (masks d.length)).length ≤ 2^d.length*(4*d.length*d.length) := by
  rw [← count]
  exact comparisons k p d _

end ATL.Complexity.SATCandidateTable
