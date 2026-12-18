import ATL.Encoding.ListedScan

/-! Indexed input with listed moves. The type fixes the arity, state bounds
and nonempty menus. The singleton law is checked by the compiler. -/
namespace ATL.Encoding.Listed
open Block
variable {k p q : Nat}

structure Row (k p q : Nat) where
  labels : Vector Bool p
  moves : Fin k → List (List (Fin q))
  positive : ∀ a, 0 < (moves a).length

namespace Row
variable (r : Row k p q)

def menus : Menus k := fun a => ⟨(r.moves a).length, r.positive a⟩
abbrev Profile := Joint r.menus

def allows (a : Fin k) (i : Fin (r.menus a).val) (t : Fin q) :=
  t ∈ (r.moves a).get i

def common (j : r.Profile) (t : Fin q) := ∀ a, r.allows a (j a) t

def Valid := ∀ j : r.Profile, ∃ t, ∀ u, r.common j u ↔ u = t

/-- Select one proposal per player. Charge one player visit and each menu
cell traversed to reach its selected position. -/
def select (j : r.Profile) : List (Fin k) → List (List (Fin q)) × Nat
  | [] => ([], 1)
  | a :: as =>
    let x := pick (r.moves a) (j a).val
    let rest := select j as
    (x.1 :: rest.1, x.2 + rest.2 + 1)

theorem select_spec (j : r.Profile) (as : List (Fin k)) :
    (r.select j as).1 = as.map (fun a => (r.moves a).get (j a)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [select, pick_spec _ (j a)]
    simp only [ih, List.map_cons]

def evaluate (j : r.Profile) : Option (Fin q) × Nat :=
  let xs := r.select j (List.finRange k)
  let hit := resolve xs.1
  (hit.1, xs.2 + hit.2)

theorem evaluate_iff (j : r.Profile) (t : Fin q) :
    (r.evaluate j).1 = some t ↔ ∀ u, r.common j u ↔ u = t := by
  simp only [evaluate, resolve_iff, select_spec, List.forall_mem_map, List.mem_finRange,
    forall_const, common, allows]

/-- Only use this totalization after validating the row. Invalid rows are
rejected by emit, even if the fallback happens to be a legal state. -/
def target (s : Fin q) (j : r.Profile) := (r.evaluate j).1.getD s

theorem evaluated (ok : r.Valid) (s : Fin q) (j : r.Profile) :
    (r.evaluate j).1 = some (r.target s j) := by
  obtain ⟨t, ht⟩ := ok j
  simp [target, (r.evaluate_iff j t).mpr ht]

theorem singleton (ok : r.Valid) (s : Fin q) (j : r.Profile) (t : Fin q) :
    r.common j t ↔ t = r.target s j :=
  (r.evaluate_iff j _).mp (r.evaluated ok s j) t

def compiled (s : Fin q) : GameRow k p q := ⟨r.labels, r.menus, r.target s⟩

structure Report where
  ok : Bool
  bits : Word
  inspections : Nat

/-- Process the whole enumeration even on failure. Only successful
intersections contribute a destination field. -/
def emit : List r.Profile → Report
  | [] => ⟨true, [], 0⟩
  | j :: js =>
    let hit := r.evaluate j
    let rest := emit js
    match hit.1 with
    | none => ⟨false, rest.bits, hit.2 + rest.inspections⟩
    | some t => ⟨rest.ok, putIndex t rest.bits, hit.2 + rest.inspections⟩

theorem emit_ok (js : List r.Profile) :
    (r.emit js).ok = true ↔ ∀ j ∈ js, ∃ t, ∀ u, r.common j u ↔ u = t := by
  induction js with
  | nil => simp [emit]
  | cons j js ih =>
    rw [List.forall_mem_cons, ← ih, emit]
    simp only [← evaluate_iff]
    cases (r.evaluate j).1 <;> simp

theorem emit_bits (ok : r.Valid) (s : Fin q) (js : List r.Profile) :
    (r.emit js).bits = js.flatMap (fun j => putIndex (r.target s j) []) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [emit, r.evaluated ok s j, List.flatMap_cons, ih, ← putIndex_append, List.nil_append]

def run : Report :=
  let out := r.emit (fullProfiles r.menus)
  ⟨out.ok, r.labels.toList ++ (Block.positive.seq k).bits r.menus ++ out.bits, out.inspections⟩

theorem run_ok : r.run.ok = true ↔ r.Valid := by
  change (r.emit _).ok = true ↔ _
  rw [emit_ok]
  exact ⟨fun h j => h j (mem_fullProfiles _ _), fun h j _ => h j⟩

theorem run_bits (ok : r.Valid) (s : Fin q) :
    r.run.bits = (r.compiled s).bits := by
  simp only [run, r.emit_bits ok s, compiled, GameRow.bits, tableBlock_order]

theorem read_after_run (ok : r.Valid) (s : Fin q) (tail : Word) :
    readRow k p q (r.run.bits ++ tail) = some (r.compiled s, tail) :=
  (readRow_iff ..).mpr (by rw [r.run_bits ok s])

end Row
end ATL.Encoding.Listed
