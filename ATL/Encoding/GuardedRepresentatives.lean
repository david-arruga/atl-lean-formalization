import ATL.Encoding.GuardedRow

/-! A guard can distinguish a legal value mentioned by an atom from
other actions. All unmentioned actions have the same equality pattern.
Compute one representative for that class when it exists. No operation
enumerates the full menu unless its width is already bounded by the
number of syntactic occurrences plus one. Indices are words. -/
namespace ATL.Encoding.Guarded.Compression
variable (d : Block.Positive)

/-- Collect the legal mentions and count all syntactic occurrences in
one pass. Repetitions may stay. Charge a list read, bound test, possible
cons, increment and pair. -/
def legal : List Nat → Bill (List (Fin d.val) × Nat)
  | [] => ⟨([],0),2⟩
  | x :: xs =>
    let t := legal xs
    let ys := if h : x < d.val then ⟨x,h⟩ :: t.out.1 else t.out.1
    ⟨(ys,t.out.2+1),t.cost + 5⟩

theorem legal_mem (xs : List Nat) (i : Fin d.val) :
    i ∈ (legal d xs).out.1 ↔ i.val ∈ xs := by
  induction xs with
  | nil => simp [legal]
  | cons x xs ih =>
    rw [legal]
    dsimp only
    split
    · simp [List.mem_cons,ih,← Fin.val_inj]
    · rename_i h
      have u : i.val ≠ x := by omega
      simp [ih,u]

theorem legal_count (xs : List Nat) :
    (legal d xs).out.1.length ≤ xs.length ∧ (legal d xs).out.2 = xs.length ∧
    (legal d xs).cost = 5 * xs.length + 2 := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,rfl,rfl⟩
  | cons x xs ih =>
    simp only [legal,List.length_cons,ih.2.1,ih.2.2,true_and]
    split
    · rw [List.length_cons]; omega
    · omega

/-- Full scan including repetitions. Pay for the list test, comparison
and Boolean combination, and a final empty test. -/
def contains (v : Nat) : List Nat → Bill Bool
  | [] => ⟨false,1⟩
  | x :: xs =>
    let t := contains v xs
    ⟨(v == x) || t.out,t.cost+3⟩

theorem contains_spec (v : Nat) (xs : List Nat) :
    ((contains v xs).out = true ↔ v ∈ xs) ∧ (contains v xs).cost = 3*xs.length+1 := by
  induction xs with
  | nil => simp [contains]
  | cons x xs ih =>
    simp only [contains,Bool.or_eq_true,beq_iff_eq,ih.1,ih.2,List.mem_cons,List.length_cons,
      true_and]
    omega

/-- Descend from n-1 to zero. Stop at the first missing value. -/
def unused (xs : List Nat) : Nat → Bill (Option Nat)
  | 0 => ⟨none,1⟩
  | n+1 =>
    let h := contains n xs
    if h.out then
      let t := unused xs n
      ⟨t.out,h.cost + t.cost + 5⟩
    else ⟨some n,h.cost + 5⟩

theorem unused_none (xs : List Nat) (n : Nat) :
    (unused xs n).out = none ↔ ∀ v < n, v ∈ xs := by
  induction n with
  | zero => simp [unused]
  | succ n ih =>
    rw [unused]
    dsimp only
    split
    · rename_i h
      rw [ih]
      have m := (contains_spec n xs).1.mp h
      exact ⟨fun b v u => (Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u)).elim
        (fun e => e.symm ▸ m) (b v),fun b v u => b v (Nat.lt_succ_of_lt u)⟩
    · rename_i h
      exact iff_of_false (by simp) (fun b => h ((contains_spec n xs).1.mpr
        (b n (Nat.lt_succ_self _))))

theorem unused_some (xs : List Nat) (n v : Nat) (h : (unused xs n).out = some v) :
    v < n ∧ v ∉ xs := by
  induction n with
  | zero => simp [unused] at h
  | succ n ih =>
    rw [unused] at h
    dsimp only at h
    split at h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1,(ih h).2⟩
    · rename_i m
      have e : n = v := Option.some.inj h
      subst v
      exact ⟨Nat.lt_succ_self _,fun b => m ((contains_spec n xs).1.mpr b)⟩

theorem unused_cost (xs : List Nat) (n : Nat) :
    (unused xs n).cost ≤ n * (3*xs.length+6) + 1 := by
  induction n with
  | zero => simp [unused]
  | succ n ih =>
    rw [unused,Nat.succ_mul]
    dsimp only
    split <;> simp only [(contains_spec ..).2] <;> omega

/-- If all values below the cutoff occur, every legal value occurs.
In the long-menu case the alternative would inject more distinct
values into the list than its length permits. -/
theorem exhausted (xs : List Nat)
    (h : (unused xs (min d.val (xs.length+1))).out = none) (i : Fin d.val) :
    i.val ∈ xs := by
  have b := (unused_none _ _).mp h
  by_cases e : d.val ≤ xs.length+1
  · rw [Nat.min_eq_left e] at b
    exact b _ i.isLt
  · rw [Nat.min_eq_right (by omega)] at b
    have sub : List.range (xs.length+1) ⊆ xs :=
      fun _ m => b _ (List.mem_range.mp m)
    have t := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at t
    omega

/-- Prepend at most one default, paying for the cutoff arithmetic,
case split, range check and possible cons. The range check succeeds
on every value returned by the bounded search. -/
def compress (xs : List Nat) : Bill (List (Fin d.val)) :=
  let t := legal d xs
  let u := unused xs (min d.val (t.out.2 + 1))
  let ys := match u.out with
    | none => t.out.1
    | some v => if h : v < d.val then ⟨v,h⟩ :: t.out.1 else t.out.1
  ⟨ys,t.cost + u.cost + 7⟩

def reps (xs : List Nat) := (compress d xs).out

theorem reps_eq (xs : List Nat) :
    reps d xs = match (unused xs (min d.val (xs.length+1))).out with
    | none => (legal d xs).out.1
    | some v => if h : v < d.val then ⟨v,h⟩ :: (legal d xs).out.1 else (legal d xs).out.1 := by
  simp only [reps,compress,(legal_count ..).2.1]

theorem compress_cost (xs : List Nat) :
    (compress d xs).cost ≤ 32*(xs.length+1)^2 := by
  have b := Nat.le_trans (unused_cost xs (min d.val (xs.length+1)))
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) 1)
  simp only [compress,(legal_count ..).2.1,(legal_count ..).2.2]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add xs.length,← Nat.mul_assoc,Nat.mul_comm xs.length 3,
    Nat.mul_assoc 3,Nat.mul_comm xs.length 6] at b
  rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add xs.length,Nat.mul_one]
  omega

theorem reps_length (xs : List Nat) : (reps d xs).length ≤ xs.length + 1 := by
  have b := (legal_count d xs).1
  rw [reps_eq]
  split
  · omega
  · split
    · rw [List.length_cons]
      omega
    · omega

theorem reps_mentioned (xs : List Nat) (i : Fin d.val) (h : i.val ∈ xs) :
    i ∈ reps d xs := by
  have b := (legal_mem d xs i).mpr h
  rw [reps_eq]
  split
  · exact b
  · split
    · exact .tail _ b
    · exact b

theorem reps_missing (xs : List Nat) (i : Fin d.val) (h : i.val ∉ xs) :
    ∃ j ∈ reps d xs, j.val ∉ xs := by
  cases e : (unused xs (min d.val (xs.length+1))).out with
  | none => exact False.elim (h (exhausted d xs e i))
  | some v =>
    have u := unused_some _ _ _ e
    have hv := (Nat.lt_min.mp u.1).1
    refine ⟨⟨v,hv⟩,?_,u.2⟩
    rw [reps_eq,e]
    simp [hv]

theorem reps_cover (xs : List Nat) (i : Fin d.val) :
    ∃ j ∈ reps d xs, ∀ v ∈ xs, (i.val = v ↔ j.val = v) := by
  by_cases h : i.val ∈ xs
  · exact ⟨i,reps_mentioned d xs i h,fun _ _ => Iff.rfl⟩
  · obtain ⟨j,hj,m⟩ := reps_missing d xs i h
    exact ⟨j,hj,fun v hv => iff_of_false (fun e => h (e.symm ▸ hv)) (fun e => m (e.symm ▸ hv))⟩

theorem reps_nonempty (xs : List Nat) : reps d xs ≠ [] := by
  obtain ⟨j,m,_⟩ := reps_cover d xs ⟨0,d.property⟩
  exact List.ne_nil_of_mem m

theorem reps_pos (xs : List Nat) : 0 < (reps d xs).length :=
  List.length_pos_iff.mpr (reps_nonempty d xs)

end ATL.Encoding.Guarded.Compression
