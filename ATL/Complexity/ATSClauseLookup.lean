import ATL.Complexity.ATSClauseBits

/-! MC-011. A variable name is an arbitrary binary string. The first
matching position is determined by individual bit tests. An unsuccessful
search returns the list length, outside the set of valid positions. -/
namespace ATL.Complexity.ATSClauses.Binary
open Encoding Guarded

/-- Two list inspections at the end. At a shared head charge for
the two cells, their bit comparison and the branch. -/
def same : Word → Word → Bill Bool
  | [], [] => ⟨true,2⟩
  | [], _ :: _ | _ :: _, [] => ⟨false,2⟩
  | a :: xs, b :: ys =>
    if a = b then
      let r := same xs ys
      ⟨r.out,r.cost+4⟩
    else ⟨false,4⟩

theorem same_iff (xs ys : Word) : (same xs ys).out = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [same]
  | cons a xs ih =>
    cases ys with
    | nil => simp [same]
    | cons b ys => by_cases h : a = b <;> simp [same,h,ih]

theorem same_cost (xs ys : Word) : (same xs ys).cost ≤ 4*xs.length+2 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [same]
  | cons a xs ih =>
    cases ys with
    | nil => simp [same]
    | cons b ys =>
      have := ih ys
      rw [same,List.length_cons]
      split <;> simp only <;> omega

theorem same_self (xs : Word) : (same xs xs).cost = 4*xs.length+2 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [same,if_true,ih,List.length_cons]; omega

def cells : List Word → Nat
  | [] => 0
  | x :: xs => x.length+1+cells xs

/-- The scan projects the stored name first. A failed comparison
is charged against the stored bits even when the query is longer. -/
def seek (key : Word) : List Word → Bill Nat
  | [] => ⟨0,2⟩
  | x :: xs =>
    let e := same x key
    if e.out then ⟨0,e.cost+3⟩
    else
      let r := seek key xs
      ⟨r.out+1,e.cost+r.cost+4⟩

theorem seek_eq (key : Word) (xs : List Word) :
    (seek key xs).out = xs.idxOf key := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = key
    · subst x
      simp only [seek,(same_iff _ _).mpr rfl,if_true,List.idxOf_cons_self]
    · have he : (x == key) = false := by simp [h]
      simp only [seek, same_iff,h,if_false,ih,List.idxOf_cons,he,cond_false]

theorem seek_cost (key : Word) (xs : List Word) :
    (seek key xs).cost ≤ 6*cells xs+2 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := same_cost x key
    simp only [seek,cells]
    split <;> simp only <;> omega

theorem seek_hit (key : Word) (xs : List Word) :
    (seek key xs).out < xs.length ↔ key ∈ xs := by
  rw [seek_eq,List.idxOf_lt_length_iff]

theorem seek_miss (key : Word) (xs : List Word) :
    (seek key xs).out = xs.length ↔ key ∉ xs := by
  rw [← seek_hit,seek_eq]
  have := List.idxOf_le_length (a:=key) (l:=xs)
  omega

variable {m n : Nat}
def code (i : Fin m) : Word := putIndex i []

theorem code_inj {a b : Fin m} : code a = code b ↔ a = b := by
  constructor
  · intro h
    have e := congrArg (readIndex m) h
    simp only [code,readIndex_putIndex,Option.some.injEq,Prod.mk.injEq] at e
    exact e.1
  · exact fun h => congrArg code h

theorem code_position (a : Fin m) (xs : List (Fin m)) :
    (seek (code a) (xs.map code)).out = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i = a
    · subst i
      rw [seek_eq,List.map_cons,List.idxOf_cons_self,List.idxOf_cons_self]
    · have he : (i == a) = false := by simp [h]
      simp only [List.map_cons,seek,same_iff,code_inj,h,if_false,ih,List.idxOf_cons,he,cond_false]

theorem seek_slot (x : Instance m n) (j : Fin n) (i : Fin 3) :
    (seek (code (x.clause j i).1) ((ids x).map code)).out =
      (slot x (x.clause j i).1).val := by
  rw [code_position,slot,dif_pos (id_mem x j i)]

theorem seek_slot_cost (x : Instance m n) (a : Fin m) :
    (seek (code a) ((ids x).map code)).cost ≤ 6*(3*n*(indexWidth m+1))+2 := by
  have eq (xs : List (Fin m)) : cells (xs.map code) = xs.length*(indexWidth m+1) := by
    induction xs with
    | nil => simp [cells]
    | cons i xs ih =>
      rw [List.map_cons,cells,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
      rw [code,putIndex_length,List.length_nil,Nat.add_zero]
  exact Nat.le_trans (seek_cost _ _) (by rw [eq,ids_length]; exact Nat.le_refl _)

end ATL.Complexity.ATSClauses.Binary
