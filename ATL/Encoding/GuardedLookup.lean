import ATL.Encoding.GuardedRow

/-! Indexed move names for LMO08 Definition 2.1. The source lists
distinct natural names in any order. Return their zero-based positions
without enumerating the numeric range up to the largest name. -/
namespace ATL.Encoding.Guarded.Sparse

/-- Two units for the empty case. On a hit, read the cons, compare
and return a tagged zero. Otherwise also inspect the recursive result,
increment a successful index and return a tag. Names are words. -/
def lookup (v : Nat) : List Nat → Bill (Option Nat)
  | [] => ⟨none,2⟩
  | x :: xs =>
    if x = v then ⟨some 0,3⟩
    else
      let t := lookup v xs
      ⟨t.out.map Nat.succ,t.cost+5⟩

theorem absent (v : Nat) (xs : List Nat) : (lookup v xs).out = none ↔ v ∉ xs := by
  induction xs with
  | nil => simp [lookup]
  | cons x xs ih =>
    by_cases h : x = v
    · simp [lookup,h]
    · simp [lookup,h,Ne.symm h,ih]

theorem found (v : Nat) (xs : List Nat) (h : xs.Nodup) (i : Nat) :
    (lookup v xs).out = some i ↔ xs[i]? = some v := by
  induction xs generalizing i with
  | nil => simp [lookup]
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp h
    by_cases e : x = v
    · subst x
      cases i with
      | zero => simp [lookup]
      | succ i =>
        have u : xs[i]? ≠ some v := by
          intro b
          obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp b
          exact hn (List.getElem_mem l)
        simp [lookup,u]
    · cases i with
      | zero => simp [lookup,e]
      | succ i =>
        simp only [lookup,if_neg e,List.getElem?_cons_succ,← ih hd]
        cases (lookup v xs).out <;> simp

theorem exact_index (v : Nat) (xs : List Nat) (h : xs.Nodup) (i : Nat) :
    (lookup v xs).out = some i ↔ ∃ hi : i < xs.length, xs[i] = v := by
  rw [found v xs h,List.getElem?_eq_some_iff]

theorem at_index (xs : List Nat) (h : xs.Nodup) (i : Fin xs.length) :
    (lookup (xs.get i) xs).out = some i.val :=
  (exact_index _ _ h _).2 ⟨i.isLt,rfl⟩

theorem charges (v : Nat) (xs : List Nat) :
    (lookup v xs).cost = match (lookup v xs).out with
      | some i => 5*i+3
      | none => 5*xs.length+2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = v
    · simp [lookup,h]
    · simp only [lookup,if_neg h,ih,List.length_cons]
      cases (lookup v xs).out <;> simp <;> omega

theorem lookup_cost (v : Nat) (xs : List Nat) :
    (lookup v xs).cost ≤ 5*xs.length+2 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [lookup,List.length_cons]
    split <;> dsimp only <;> omega

structure Menu where
  names : List Nat
  positive : 0 < names.length
  unique : names.Nodup

namespace Menu
variable (m : Menu)

def count : Block.Positive := ⟨m.names.length,m.positive⟩
def Action := {v : Nat // v ∈ m.names}
def name (i : Fin m.count.val) : m.Action := ⟨m.names.get i,List.get_mem ..⟩

theorem onto (u : m.Action) : ∃ i, m.name i = u := by
  obtain ⟨i,h⟩ := List.mem_iff_get.mp u.property
  exact ⟨i,Subtype.ext h⟩

theorem one_to_one (i j : Fin m.count.val) (eq : m.name i = m.name j) : i = j := by
  have a := at_index m.names m.unique i
  have b := at_index m.names m.unique j
  change (lookup (m.name i).val m.names).out = some i.val at a
  rw [eq] at a
  exact Fin.ext (Option.some.inj (a.symm.trans b))

end Menu
end ATL.Encoding.Guarded.Sparse
