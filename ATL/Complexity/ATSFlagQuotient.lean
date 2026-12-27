import ATL.Complexity.ATSFlagChoice

/-! Division for the rightmost-fastest product numberings.
Count all positive multiples up to the dividend. -/
namespace ATL.Complexity.ATSRetained.Family
open Encoding
open ATSPrintIndex (unary)
variable {X : Type} {C : Context X} {a b : X → Nat} {c : X → Bool}

theorem select (p : Bit C c) (u : Num C a) (v : Num C b) :
    Num C (fun x => if c x then a x else b x) := by
  have eq (x : X) : unary (if c x then a x else b x) =
      (if c x then unary (a x) else unary (b x)) := by cases c x <;> rfl
  unfold Num
  simp only [eq]
  exact branch p u v

theorem multiples (n d : Nat) (pos : 0 < d) (k : Nat) :
    (List.range k).flatMap (fun i => if decide (n < (i+1)*d) then [] else [true]) =
      unary (min k (n/d)) := by
  induction k with
  | zero => simp [unary]
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih]
    by_cases h : k+1 ≤ n/d
    · have e := (Nat.le_div_iff_mul_le pos).mp h
      rw [if_neg (by simp; omega),Nat.min_eq_left h,
        Nat.min_eq_left (show k ≤ n/d by omega),unary,unary,← List.replicate_append_replicate]
      rfl
    · have e := mt (Nat.le_div_iff_mul_le pos).mpr h
      rw [if_pos (by simp; omega),List.append_nil,Nat.min_eq_right (by omega : n/d ≤ k),
        Nat.min_eq_right (by omega : n/d ≤ k+1)]

theorem quotient (u : Num C a) (v : Num C b) (pos : ∀ x, 0 < b x) :
    Num C (fun x => a x / b x) := by
  let f := fun (x : X) (i : Fin (a x)) =>
    if decide (a x < (i.val+1)*b x) then ([] : Word) else [true]
  have eq (x : X) : unary (a x / b x) = (List.finRange (a x)).flatMap (f x) := by
    have e : (List.finRange (a x)).map Fin.val = List.range (a x) := by
      apply List.ext_getElem <;> simp
    have h := multiples (a x) (b x) (pos x) (a x)
    rw [Nat.min_eq_right (Nat.div_le_self _ _),← e,List.flatMap_map] at h
    exact h.symm
  unfold Num
  simp only [eq]
  apply enumerate u (f:=f)
  have t := product (plus (index u) (constant _ 1)) (lift u v)
  exact branch (lt (lift u u) t) (fixed _ []) (fixed _ [true])

theorem remainder (u : Num C a) (v : Num C b) (pos : ∀ x, 0 < b x) :
    Num C (fun x => a x % b x) := by
  have eq (x : X) : a x % b x = a x - b x * (a x / b x) := by
    have := Nat.mod_add_div (a x) (b x)
    omega
  simp only [eq]
  exact sub u (product v (quotient u v pos))

theorem finite {n : Nat} {i : X → Fin n} (u : Num C (fun x => (i x).val))
    (f : Fin n → Word) : Emit C (fun x => f (i x)) := by
  let piece := fun (x : X) (j : Fin n) => if i x == j then f j else []
  have aux (xs : List (Fin n)) (x : X) (nd : xs.Nodup) :
      xs.flatMap (piece x) = if i x ∈ xs then f (i x) else [] := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.nodup_cons] at nd
      rw [List.flatMap_cons,ih nd.2]
      by_cases h : i x = j
      · simp [piece,h,nd.1]
      · simp [piece,h]
  have eq (x : X) : f (i x) = (List.finRange n).flatMap (piece x) := by
    rw [aux _ x (List.nodup_finRange _),if_pos (List.mem_finRange _)]
  simp only [eq]
  apply static _ (f:=piece)
  intro j
  exact branch (finEqual (n:=fun _ => n) (i:=i) (j:=fun _ => j) u (constant C j.val))
    (fixed C (f j)) (fixed C [])

end ATL.Complexity.ATSRetained.Family
