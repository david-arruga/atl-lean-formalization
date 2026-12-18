import ATL.Encoding.ListedLength

/-! Materialize and reuse menu lengths. The traversal counter includes
one final nil test for every player, even on a semantically invalid row. -/
namespace ATL.Encoding.Listed
open Block
variable {k p q : Nat}

def measure {α : Type} : List α → Nat × Nat
  | [] => (0, 1)
  | _ :: xs =>
    let r := measure xs
    (r.1+1, r.2+1)

theorem measure_eq {α : Type} (xs : List α) : measure xs = (xs.length, xs.length+1) := by
  induction xs <;> simp [measure, *]

namespace Row
variable (r : Row k p q)

def cache : Vector (Positive × Nat) k :=
  Vector.ofFn fun a =>
    let size := measure (r.moves a)
    (⟨size.1, by simp only [size, measure_eq]; exact r.positive a⟩, size.2)

def widths (v : Vector (Positive × Nat) k) : Menus k := fun a => v[a.val].1

theorem widths_cache : widths r.cache = r.menus := by
  funext a
  apply Subtype.ext
  simp [widths, cache, measure_eq, menus]

def visits (v : Vector (Positive × Nat) k) :=
  ((List.finRange k).map fun a => v[a.val].2).sum

theorem visits_cache : visits r.cache = choices r.menus + k := by
  have aux (as : List (Fin k)) :
      (as.map fun a => r.cache[a.val].2).sum =
        (as.map fun a => (r.menus a).val).sum + as.length := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      have h : r.cache[a.val].2 = (r.menus a).val + 1 := by simp [cache, measure_eq, menus]
      rw [h, List.length_cons]
      omega
  rw [visits, aux, List.length_finRange]
  rfl

/-- Only the type of the profiles changes in this cast. The same vector
supplies the menu headers and the radices used to generate profiles. -/
def runWith (d : Menus k) (h : d = r.menus) : Report × Nat :=
  let build := ProfileCost.build (fun a => (d a).val) (fun a => List.finRange (d a).val)
  let js : List (Joint r.menus) := cast (congrArg (fun m => List (Joint m)) h) build.1
  let out := r.emit js
  (⟨out.ok, r.labels.toList ++ (Block.positive.seq k).bits d ++ out.bits, out.inspections⟩, build.2)

def prepared : Report × Nat × Nat :=
  let v := r.cache
  let out := r.runWith (widths v) r.widths_cache
  (out.1, visits v, out.2)

theorem runWith_eq (d : Menus k) (h : d = r.menus) :
    r.runWith d h = (r.run, r.build.2) := by
  subst d
  simp only [runWith, ProfileCost.erase, run, fullProfiles, build]
  rfl

theorem prepared_eq : r.prepared = (r.run, choices r.menus + k, r.build.2) := by
  simp only [prepared, runWith_eq, visits_cache]

theorem partial_bits (js : List r.Profile) :
    (r.emit js).bits.length ≤ js.length * indexWidth q := by
  induction js with
  | nil => simp [emit]
  | cons j js ih =>
    rw [emit, List.length_cons, Nat.succ_mul]
    cases (r.evaluate j).1 <;> simp only [putIndex_length] <;> omega

/-- Charge the row prefix and even the partial output of a rejected row. -/
theorem run_length_le :
    r.run.bits.length ≤ p + (choices r.menus + k) + entries r.menus * indexWidth q := by
  have aux (xs : List (Fin k)) :
      (xs.map (fun a => (r.menus a).val + 1)).sum =
        (xs.map (fun a => (r.menus a).val)).sum + xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
  have heads : ((Block.positive.seq k).bits r.menus).length = choices r.menus + k := by
    rw [Block.seq_length]
    simp [Block.positive, putHeader_length, aux, choices]
  have h := r.partial_bits (fullProfiles r.menus)
  rw [fullProfiles_length] at h
  simp only [run, List.length_append, Vector.length_toList, heads]
  exact Nat.add_le_add_left h _

end Row
end ATL.Encoding.Listed
