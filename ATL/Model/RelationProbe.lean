import ATL.Model.CoalitionRounds

namespace ATL.RelationCheck
variable {q r p k : Nat}

/-! A full traversal price. An event is a read of one old pair
for a pair of outcomes. Every branch is charged, including repeated
outcomes. Label and retention tests are separate. -/

structure Report where
  result : Bool
  reads : Nat
  deriving Repr, DecidableEq

def every (xs : List α) (f : α → Report) : Report :=
  let v := xs.map f
  ⟨v.all Report.result, (v.map Report.reads).sum⟩

def someOf (xs : List α) (f : α → Report) : Report :=
  let v := xs.map f
  ⟨v.any Report.result, (v.map Report.reads).sum⟩

theorem every_eq (xs : List α) (f : α → Report) :
    (every xs f).result = true ↔ ∀ x ∈ xs, (f x).result = true := by
  simp [every]

theorem some_eq (xs : List α) (f : α → Report) :
    (someOf xs f).result = true ↔ ∃ x ∈ xs, (f x).result = true := by
  simp [someOf]

abbrev Menu (S : Type) := List (List S)
def mass (xs : Menu S) := (xs.map List.length).sum

def replies (R : S → T → Bool) (x : List S) (y : List T) :=
  every y fun v => someOf x fun u => ⟨R u v,1⟩

def matchesAt (R : S → T → Bool) (xs : Menu S) (ys : Menu T) :=
  every xs fun x => someOf ys fun y => replies R x y

theorem matchesAt_eq (R : S → T → Bool) (xs : Menu S) (ys : Menu T) :
    (matchesAt R xs ys).result = true ↔
      ∀ x ∈ xs, ∃ y ∈ ys, ∀ v ∈ y, ∃ u ∈ x, R u v = true := by
  simp only [matchesAt,replies,every_eq,some_eq]

theorem reply_reads (R : S → T → Bool) (x : List S) (y : List T) :
    (replies R x y).reads = x.length*y.length := by
  simp [replies,every,someOf,Function.comp_def,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem move_reads (R : S → T → Bool) (x : List S) (ys : Menu T) :
    (someOf ys (replies R x)).reads = x.length * mass ys := by
  simp only [someOf,List.map_map,Function.comp_def,reply_reads,mass]
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem reads (R : S → T → Bool) (xs : Menu S) (ys : Menu T) :
    (matchesAt R xs ys).reads = mass xs * mass ys := by
  simp only [matchesAt,every,List.map_map,Function.comp_def,move_reads]
  unfold mass
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.add_mul]

end ATL.RelationCheck
